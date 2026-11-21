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

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmmm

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

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (5,7,3) true, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht1 (by rfl)
  let tb17 := (Bracket.fact (5,7,3) true) :: (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨458, false, (25161187/62750000)⟩, ⟨145, false, (11991/25000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (51770779331/156875000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (25161187/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((25161187/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11991/25000))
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
    cap_seed hs (3,4,5) true (1510758081/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1510758081/3125000000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1303301971/1575025000))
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
    cap_seed hs (0,3,8) true (558181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((558181/1000000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (51770779331/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-51770779331/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (2,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(1,[257, 49]), (-1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (5,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 4 0 6 7 8
def clause : Clause := [[(-1,[67, 248]), (-1,[678, 24]), (-1,[78, 246]), (1,[68, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 50, 28], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [7, 37, 31], ⟨346, false, (297443/1000000)⟩⟩, ⟨.polynomial 2, [75, 53, 73, 58, 21], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [76, 38, 72, 56, 19], ⟨235, true, (20207/200000)⟩⟩, ⟨.polynomial 4, [1, 42, 57, 45, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 4, [2, 43, 58, 46, 16], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 5, [73, 56, 72, 57, 25], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [59, 30, 54, 36, 8], ⟨259, true, (29521/250000)⟩⟩]
def state0 : List Endpoint := [⟨259, true, (29521/250000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (20207/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨126, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [50, 31, 45, 37, 9], ⟨359, true, (77127/500000)⟩⟩, ⟨.polynomial 8, [80, 50, 76, 6, 18], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [61, 33, 55, 41, 18], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 10, [62, 33, 57, 4, 10], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 11, [61, 75, 55, 80, 60, 76, 30], ⟨479, true, (112813/1000000)⟩⟩, ⟨.polynomial 12, [50, 56, 36, 67, 4, 59, 15], ⟨257, true, (25737/250000)⟩⟩, ⟨.polynomial 13, [82, 57, 78, 62, 79, 6, 31], ⟨457, true, (54619/500000)⟩⟩, ⟨.polynomial 14, [87, 51, 65, 84, 81, 11, 21], ⟨26, true, (5371/31250)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (5371/31250)⟩, ⟨457, true, (54619/500000)⟩, ⟨257, true, (25737/250000)⟩, ⟨479, true, (112813/1000000)⟩, ⟨147, true, (22227/200000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨359, true, (77127/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [86, 7, 59, 85, 73, 12, 33], ⟨357, true, (124203/1000000)⟩⟩, ⟨.polynomial 16, [67, 0, 44, 13, 66, 53, 23], ⟨267, true, (97/1000)⟩⟩, ⟨.polynomial 17, [41, 58, 7, 54, 47, 52, 19], ⟨369, true, (94999/1000000)⟩⟩, ⟨.polynomial 18, [15, 12, 55, 70, 74, 50, 24], ⟨256, true, (50929/500000)⟩⟩, ⟨.polynomial 19, [62, 42, 51, 52, 57, 47, 25], ⟨567, true, (24379/250000)⟩⟩, ⟨.polynomial 20, [16, 42, 62, 64, 18, 8, 30], ⟨379, true, (9873/100000)⟩⟩, ⟨.polynomial 21, [6, 88, 72], ⟨24, true, (22367/62500)⟩⟩, ⟨.polynomial 22, [93, 87, 9], ⟨25, true, (72237/250000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (72237/250000)⟩, ⟨24, true, (22367/62500)⟩, ⟨379, true, (9873/100000)⟩, ⟨567, true, (24379/250000)⟩, ⟨256, true, (50929/500000)⟩, ⟨369, true, (94999/1000000)⟩, ⟨267, true, (97/1000)⟩, ⟨357, true, (124203/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [89, 88, 9], ⟨45, true, (147619/500000)⟩⟩, ⟨.polynomial 24, [90, 86, 13], ⟨14, true, (59427/200000)⟩⟩, ⟨.polynomial 25, [90, 85, 5], ⟨56, true, (70879/250000)⟩⟩, ⟨.polynomial 26, [77, 7, 57], ⟨245, true, (143929/500000)⟩⟩, ⟨.polynomial 27, [78, 10, 55], ⟨247, true, (283/1000)⟩⟩, ⟨.polynomial 28, [75, 11, 51], ⟨126, true, (283/1000)⟩⟩, ⟨.polynomial 29, [4, 45], ⟨15, true, (51267/500000)⟩⟩, ⟨.polynomial 30, [56, 31], ⟨578, true, (169643/1000000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (169643/1000000)⟩, ⟨15, true, (51267/500000)⟩, ⟨126, true, (283/1000)⟩, ⟨247, true, (283/1000)⟩, ⟨245, true, (143929/500000)⟩, ⟨56, true, (70879/250000)⟩, ⟨14, true, (59427/200000)⟩, ⟨45, true, (147619/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [27], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 32, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 33, [76], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [54, 85, 101, 19, 106, 44], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 86, 102, 20, 26, 3, 41], ⟨136, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 87, 103, 21, 11, 88], ⟨146, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 88, 104, 22, 101, 30, 67], ⟨569, true, (4819/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [57, 25, 103, 109, 99, 84, 62], ⟨179, true, (118069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (118069/1000000)⟩, ⟨569, true, (4819/50000)⟩, ⟨146, true, (133587/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 83, 97, 110, 15, 12, 69], ⟨457, true, (157161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [58, 84, 98, 111, 14, 21, 2], ⟨567, true, (127501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [57, 1, 106, 107, 61, 52], ⟨247, false, (118289/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [58, 2, 107, 108, 56, 43], ⟨478, false, (119921/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [58, 32, 105, 109, 117, 39, 11], ⟨237, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [58, 71, 103, 111, 118, 40, 98], ⟨236, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [56, 76, 26, 96, 64, 61], ⟨56, false, (29559/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 9, 17, 97, 100, 85, 41], ⟨368, true, (47547/500000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (47547/500000)⟩, ⟨56, false, (29559/50000)⟩, ⟨236, true, (5927/62500)⟩, ⟨237, true, (12083/125000)⟩, ⟨478, false, (119921/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨567, true, (127501/1000000)⟩, ⟨457, true, (157161/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨368, true, (47547/500000)⟩, ⟨56, false, (29559/50000)⟩, ⟨236, true, (5927/62500)⟩, ⟨237, true, (12083/125000)⟩, ⟨478, false, (119921/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨567, true, (127501/1000000)⟩, ⟨457, true, (157161/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨146, true, (133587/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨15, true, (51267/500000)⟩, ⟨247, true, (283/1000)⟩, ⟨245, true, (143929/500000)⟩, ⟨25, true, (72237/250000)⟩, ⟨24, true, (22367/62500)⟩, ⟨379, true, (9873/100000)⟩, ⟨369, true, (94999/1000000)⟩, ⟨267, true, (97/1000)⟩, ⟨257, true, (25737/250000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (20207/200000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 20, 24, 25, 26, 29, 30, 34, 43, 44, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 98, 99, 101, 107, 108, 109, 110, 112, 113, 114, 117, 119, 121] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [11, 44, 22, 64, 66, 9], ⟨147, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [33, 9, 63, 65, 3, 55, 22], ⟨367, true, (15577/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [33, 53, 57, 61, 79, 21, 20], ⟨26, true, (11353/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [34, 54, 58, 62, 6, 19, 26], ⟨267, true, (66859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [34, 3, 57, 62, 81, 23, 80], ⟨27, true, (7569/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [35, 4, 58, 63, 35], ⟨347, false, (330439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [0, 55, 4, 65, 62, 58, 52], ⟨156, true, (39589/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [17, 51, 5, 60, 37, 33], ⟨347, false, (40939/62500)⟩⟩]
def state6 : List Endpoint := [⟨347, false, (40939/62500)⟩, ⟨156, true, (39589/250000)⟩, ⟨347, false, (330439/500000)⟩, ⟨27, true, (7569/62500)⟩, ⟨267, true, (66859/500000)⟩, ⟨26, true, (11353/62500)⟩, ⟨367, true, (15577/125000)⟩, ⟨147, true, (122617/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 52, 6, 61, 68, 17], ⟨147, true, (62961/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 53, 7, 62, 65, 2], ⟨157, true, (25673/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [14, 53, 58, 59, 34, 13, 77], ⟨236, true, (95869/1000000)⟩⟩, ⟨.polynomial 34, [77, 43], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 35, [78, 46], ⟨125, true, (66739/200000)⟩⟩, ⟨.polynomial 36, [10, 87, 78], ⟨24, true, (11489/31250)⟩⟩, ⟨.polynomial 37, [87, 86, 21], ⟨45, true, (343161/1000000)⟩⟩, ⟨.polynomial 38, [88, 85, 6], ⟨14, true, (155961/500000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (155961/500000)⟩, ⟨45, true, (343161/1000000)⟩, ⟨24, true, (11489/31250)⟩, ⟨125, true, (66739/200000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (95869/1000000)⟩, ⟨157, true, (25673/250000)⟩, ⟨147, true, (62961/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [88, 84, 22], ⟨56, true, (313501/1000000)⟩⟩, ⟨.polynomial 40, [82, 13, 66], ⟨247, true, (159859/500000)⟩⟩, ⟨.polynomial 41, [82, 80, 26], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 42, [78, 17, 68], ⟨347, true, (38827/125000)⟩⟩, ⟨.polynomial 43, [73, 18, 64], ⟨136, true, (38827/125000)⟩⟩, ⟨.polynomial 44, [74, 41, 29], ⟨139, true, (309799/1000000)⟩⟩, ⟨.polynomial 2, [99, 88, 98, 46, 64], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 4, [0, 80, 90, 83, 51], ⟨234, true, (21621/200000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨139, true, (309799/1000000)⟩, ⟨136, true, (38827/125000)⟩, ⟨347, true, (38827/125000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨247, true, (159859/500000)⟩, ⟨56, true, (313501/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [1, 81, 91, 84, 59], ⟨138, true, (113021/1000000)⟩⟩, ⟨.polynomial 45, [81, 25, 80, 0, 35], ⟨358, true, (24391/250000)⟩⟩, ⟨.polynomial 5, [10, 91, 100, 92, 68], ⟨146, true, (6779/50000)⟩⟩, ⟨.polynomial 46, [12, 72, 42, 77, 40], ⟨59, true, (4233/31250)⟩⟩, ⟨.polynomial 6, [45, 73, 15, 78, 41], ⟨259, true, (188903/1000000)⟩⟩, ⟨.polynomial 7, [90, 74, 85, 79, 42], ⟨359, true, (241787/1000000)⟩⟩, ⟨.polynomial 47, [90, 75, 8, 82, 42], ⟨149, true, (28517/200000)⟩⟩, ⟨.polynomial 48, [91, 75, 84, 4, 41], ⟨147, true, (63113/500000)⟩⟩]
def state9 : List Endpoint := [⟨147, true, (63113/500000)⟩, ⟨149, true, (28517/200000)⟩, ⟨359, true, (241787/1000000)⟩, ⟨259, true, (188903/1000000)⟩, ⟨59, true, (4233/31250)⟩, ⟨146, true, (6779/50000)⟩, ⟨358, true, (24391/250000)⟩, ⟨138, true, (113021/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [14, 4, 94, 17, 20, 104, 73], ⟨479, true, (40209/250000)⟩⟩, ⟨.polynomial 49, [78, 106, 2, 105, 83, 103, 46], ⟨79, true, (12483/125000)⟩⟩, ⟨.polynomial 12, [90, 96, 79, 37, 4, 98, 61], ⟨257, true, (2881/25000)⟩⟩, ⟨.polynomial 14, [21, 90, 100, 110, 109, 60, 66], ⟨26, true, (7557/40000)⟩⟩, ⟨.polynomial 17, [81, 95, 5, 91, 86, 15, 49], ⟨369, true, (83001/500000)⟩⟩, ⟨.polynomial 50, [13, 30, 103, 92, 14, 88, 67], ⟨256, true, (52317/500000)⟩⟩, ⟨.polynomial 20, [14, 46, 98, 100, 15, 5, 71], ⟨379, true, (10803/100000)⟩⟩, ⟨.polynomial 21, [3, 113, 104], ⟨24, true, (14997/40000)⟩⟩]
def state10 : List Endpoint := [⟨24, true, (14997/40000)⟩, ⟨379, true, (10803/100000)⟩, ⟨256, true, (52317/500000)⟩, ⟨369, true, (83001/500000)⟩, ⟨26, true, (7557/40000)⟩, ⟨257, true, (2881/25000)⟩, ⟨79, true, (12483/125000)⟩, ⟨479, true, (40209/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨24, true, (14997/40000)⟩, ⟨379, true, (10803/100000)⟩, ⟨256, true, (52317/500000)⟩, ⟨369, true, (83001/500000)⟩, ⟨26, true, (7557/40000)⟩, ⟨257, true, (2881/25000)⟩, ⟨79, true, (12483/125000)⟩, ⟨147, true, (63113/500000)⟩, ⟨149, true, (28517/200000)⟩, ⟨359, true, (241787/1000000)⟩, ⟨259, true, (188903/1000000)⟩, ⟨59, true, (4233/31250)⟩, ⟨358, true, (24391/250000)⟩, ⟨234, true, (21621/200000)⟩, ⟨136, true, (38827/125000)⟩, ⟨347, true, (38827/125000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨247, true, (159859/500000)⟩, ⟨56, true, (313501/1000000)⟩, ⟨45, true, (343161/1000000)⟩, ⟨125, true, (66739/200000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (95869/1000000)⟩, ⟨157, true, (25673/250000)⟩, ⟨347, false, (40939/62500)⟩, ⟨27, true, (7569/62500)⟩, ⟨56, false, (29559/50000)⟩, ⟨478, false, (119921/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨235, true, (20207/200000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 32, 35, 41, 44, 45, 52, 53, 54, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [25, 74, 5], ⟨25, true, (5146/15625)⟩⟩, ⟨.polynomial 24, [76, 73, 8], ⟨14, true, (156113/500000)⟩⟩, ⟨.polynomial 26, [69, 4, 57], ⟨245, true, (145317/500000)⟩⟩, ⟨.polynomial 51, [76, 29], ⟨15, true, (117769/1000000)⟩⟩, ⟨.polynomial 52, [55, 32], ⟨248, true, (1839/15625)⟩⟩, ⟨.polynomial 31, [18], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 53, [2], ⟨13, true, (117769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [54, 74, 83, 11, 0, 1, 43], ⟨136, false, (304889/500000)⟩⟩]
def state11 : List Endpoint := [⟨136, false, (304889/500000)⟩, ⟨13, true, (117769/1000000)⟩, ⟨123, true, (21621/200000)⟩, ⟨248, true, (1839/15625)⟩, ⟨15, true, (117769/1000000)⟩, ⟨245, true, (145317/500000)⟩, ⟨14, true, (156113/500000)⟩, ⟨25, true, (5146/15625)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [55, 75, 84, 12, 6, 76], ⟨146, true, (135621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [56, 76, 85, 13, 20, 19, 63], ⟨569, true, (3489/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [56, 15, 84, 35, 81, 26, 60], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [56, 75, 17, 36, 88, 43, 20], ⟨357, true, (197279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [57, 76, 18, 37, 31, 9, 66], ⟨457, true, (167709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [58, 77, 19, 38, 31, 15, 3], ⟨567, true, (139857/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [56, 21, 86, 89, 93, 27, 8], ⟨237, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [55, 70, 17, 82, 61, 58], ⟨56, false, (591097/1000000)⟩⟩]
def state12 : List Endpoint := [⟨56, false, (591097/1000000)⟩, ⟨237, true, (96731/1000000)⟩, ⟨567, true, (139857/1000000)⟩, ⟨457, true, (167709/1000000)⟩, ⟨357, true, (197279/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨569, true, (3489/31250)⟩, ⟨146, true, (135621/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [54, 5, 80, 82, 38, 30, 19], ⟨367, true, (70949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [54, 72, 75, 78, 2, 34, 22], ⟨267, true, (143187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [54, 9, 32, 79, 97, 18, 96], ⟨26, true, (192909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 26, 76, 34, 28, 73, 69], ⟨579, true, (114427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [44, 73, 3, 81, 79, 76, 43], ⟨156, true, (165961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [45, 74, 4, 82, 30, 75, 1], ⟨569, true, (58583/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [51, 45, 79, 10, 101, 21, 100], ⟨27, true, (24697/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [15, 72, 6, 80, 59, 56], ⟨347, false, (654503/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, false, (654503/1000000)⟩, ⟨27, true, (24697/200000)⟩, ⟨569, true, (58583/500000)⟩, ⟨156, true, (165961/1000000)⟩, ⟨579, true, (114427/1000000)⟩, ⟨26, true, (192909/1000000)⟩, ⟨267, true, (143187/1000000)⟩, ⟨367, true, (70949/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [16, 73, 7, 81, 86, 15], ⟨147, true, (126529/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [17, 74, 8, 82, 84, 4], ⟨157, true, (104093/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [18, 75, 9, 83, 35, 76, 4], ⟨579, true, (119377/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [54, 75, 79, 80, 40, 12, 96], ⟨236, true, (95921/1000000)⟩⟩, ⟨.polynomial 36, [9, 104, 95], ⟨24, true, (378909/1000000)⟩⟩, ⟨.polynomial 37, [104, 103, 16], ⟨45, true, (353709/1000000)⟩⟩, ⟨.polynomial 38, [105, 102, 5], ⟨14, true, (312529/1000000)⟩⟩, ⟨.polynomial 39, [105, 101, 17], ⟨56, true, (325857/1000000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (325857/1000000)⟩, ⟨14, true, (312529/1000000)⟩, ⟨45, true, (353709/1000000)⟩, ⟨24, true, (378909/1000000)⟩, ⟨236, true, (95921/1000000)⟩, ⟨579, true, (119377/1000000)⟩, ⟨157, true, (104093/1000000)⟩, ⟨147, true, (126529/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨56, true, (325857/1000000)⟩, ⟨14, true, (312529/1000000)⟩, ⟨45, true, (353709/1000000)⟩, ⟨24, true, (378909/1000000)⟩, ⟨236, true, (95921/1000000)⟩, ⟨579, true, (119377/1000000)⟩, ⟨157, true, (104093/1000000)⟩, ⟨347, false, (654503/1000000)⟩, ⟨27, true, (24697/200000)⟩, ⟨569, true, (58583/500000)⟩, ⟨156, true, (165961/1000000)⟩, ⟨26, true, (192909/1000000)⟩, ⟨267, true, (143187/1000000)⟩, ⟨367, true, (70949/500000)⟩, ⟨56, false, (591097/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨136, false, (304889/500000)⟩, ⟨248, true, (1839/15625)⟩, ⟨15, true, (117769/1000000)⟩, ⟨245, true, (145317/500000)⟩, ⟨379, true, (10803/100000)⟩, ⟨149, true, (28517/200000)⟩, ⟨359, true, (241787/1000000)⟩, ⟨358, true, (24391/250000)⟩, ⟨234, true, (21621/200000)⟩, ⟨125, true, (66739/200000)⟩, ⟨249, true, (24029/62500)⟩, ⟨478, false, (119921/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 21, 24, 27, 28, 29, 33, 40, 41, 44, 45, 52, 53, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [64, 12, 52], ⟨247, true, (329187/1000000)⟩⟩, ⟨.polynomial 41, [64, 62, 16], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 43, [57, 15, 50], ⟨136, true, (163949/500000)⟩⟩, ⟨.polynomial 44, [58, 23, 18], ⟨139, true, (161239/500000)⟩⟩, ⟨.polynomial 2, [80, 69, 79, 28, 50], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 3, [81, 28, 79, 71, 48], ⟨235, true, (25449/250000)⟩⟩, ⟨.polynomial 4, [1, 63, 72, 65, 39], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 5, [8, 71, 80, 72, 53], ⟨146, true, (67831/500000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (67831/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨235, true, (25449/250000)⟩, ⟨123, true, (108109/1000000)⟩, ⟨139, true, (161239/500000)⟩, ⟨136, true, (163949/500000)⟩, ⟨129, true, (38431/125000)⟩, ⟨247, true, (329187/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 54, [68, 29, 67, 61, 42], ⟨145, true, (31481/250000)⟩⟩, ⟨.polynomial 46, [11, 58, 27, 62, 39], ⟨59, true, (35823/250000)⟩⟩, ⟨.polynomial 6, [29, 59, 35, 63, 40], ⟨259, true, (189747/1000000)⟩⟩, ⟨.polynomial 47, [70, 60, 7, 2, 40], ⟨149, true, (72919/500000)⟩⟩, ⟨.polynomial 48, [71, 60, 67, 4, 28], ⟨147, true, (25307/200000)⟩⟩, ⟨.polynomial 55, [18, 16, 74, 15, 2, 85, 53], ⟨257, true, (57871/500000)⟩⟩, ⟨.polynomial 11, [13, 4, 75, 16, 40, 85, 59], ⟨479, true, (33571/200000)⟩⟩, ⟨.polynomial 49, [64, 87, 3, 86, 68, 84, 45], ⟨79, true, (25213/250000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (25213/250000)⟩, ⟨479, true, (33571/200000)⟩, ⟨257, true, (57871/500000)⟩, ⟨147, true, (25307/200000)⟩, ⟨149, true, (72919/500000)⟩, ⟨259, true, (189747/1000000)⟩, ⟨59, true, (35823/250000)⟩, ⟨145, true, (31481/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [65, 74, 4, 72, 69, 13, 46], ⟨369, true, (172243/1000000)⟩⟩, ⟨.polynomial 50, [10, 27, 82, 73, 12, 71, 52], ⟨256, true, (105577/1000000)⟩⟩, ⟨.polynomial 20, [11, 33, 77, 79, 13, 3, 56], ⟨379, true, (2733/25000)⟩⟩, ⟨.polynomial 56, [79, 34, 10, 0, 78, 24, 48], ⟨479, true, (36199/200000)⟩⟩, ⟨.polynomial 22, [28, 91, 6], ⟨25, true, (332227/1000000)⟩⟩, ⟨.polynomial 24, [93, 90, 8], ⟨14, true, (62507/200000)⟩⟩, ⟨.polynomial 26, [86, 4, 76], ⟨245, true, (291577/1000000)⟩⟩, ⟨.polynomial 57, [23, 68], ⟨256, true, (10607/100000)⟩⟩]
def state17 : List Endpoint := [⟨256, true, (10607/100000)⟩, ⟨245, true, (291577/1000000)⟩, ⟨14, true, (62507/200000)⟩, ⟨25, true, (332227/1000000)⟩, ⟨479, true, (36199/200000)⟩, ⟨379, true, (2733/25000)⟩, ⟨256, true, (105577/1000000)⟩, ⟨369, true, (172243/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [94, 38], ⟨15, true, (117791/1000000)⟩⟩, ⟨.polynomial 31, [18], ⟨123, true, (10811/100000)⟩⟩, ⟨.polynomial 53, [1], ⟨13, true, (117791/1000000)⟩⟩, ⟨.polynomial 32, [18], ⟨134, false, (218519/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 92, 101, 39, 1, 2, 0], ⟨136, false, (76001/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [75, 93, 102, 40, 7, 94], ⟨146, true, (135663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [75, 16, 101, 38, 98, 28, 79], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [75, 92, 15, 39, 105, 25, 53], ⟨357, true, (3099/15625)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (3099/15625)⟩, ⟨179, true, (121903/1000000)⟩, ⟨146, true, (135663/1000000)⟩, ⟨136, false, (76001/125000)⟩, ⟨134, false, (218519/250000)⟩, ⟨13, true, (117791/1000000)⟩, ⟨123, true, (10811/100000)⟩, ⟨15, true, (117791/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨357, true, (3099/15625)⟩, ⟨179, true, (121903/1000000)⟩, ⟨146, true, (135663/1000000)⟩, ⟨136, false, (76001/125000)⟩, ⟨134, false, (218519/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨256, true, (10607/100000)⟩, ⟨245, true, (291577/1000000)⟩, ⟨25, true, (332227/1000000)⟩, ⟨479, true, (36199/200000)⟩, ⟨379, true, (2733/25000)⟩, ⟨369, true, (172243/1000000)⟩, ⟨79, true, (25213/250000)⟩, ⟨147, true, (25307/200000)⟩, ⟨149, true, (72919/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨136, true, (163949/500000)⟩, ⟨56, true, (325857/1000000)⟩, ⟨45, true, (353709/1000000)⟩, ⟨24, true, (378909/1000000)⟩, ⟨236, true, (95921/1000000)⟩, ⟨579, true, (119377/1000000)⟩, ⟨157, true, (104093/1000000)⟩, ⟨347, false, (654503/1000000)⟩, ⟨27, true, (24697/200000)⟩, ⟨569, true, (58583/500000)⟩, ⟨248, true, (1839/15625)⟩, ⟨359, true, (241787/1000000)⟩, ⟨125, true, (66739/200000)⟩, ⟨478, false, (119921/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 15, 16, 19, 20, 25, 29, 32, 34, 35, 36, 37, 38, 39, 40, 41, 49, 54, 57, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [43, 60, 12, 24, 18, 7, 52], ⟨457, true, (84959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [44, 61, 13, 25, 18, 7, 26], ⟨567, true, (71981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [43, 15, 70, 73, 76, 17, 7], ⟨237, true, (24183/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [42, 56, 9, 66, 47, 45], ⟨56, false, (295527/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [41, 5, 64, 66, 24, 20, 15], ⟨367, true, (72867/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 7, 21, 62, 79, 24, 78], ⟨26, true, (100127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [29, 57, 1, 63, 33, 58, 27], ⟨569, true, (117889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [38, 29, 61, 7, 81, 15, 80], ⟨27, true, (123857/1000000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (123857/1000000)⟩, ⟨569, true, (117889/1000000)⟩, ⟨26, true, (100127/500000)⟩, ⟨367, true, (72867/500000)⟩, ⟨56, false, (295527/500000)⟩, ⟨237, true, (24183/250000)⟩, ⟨567, true, (71981/500000)⟩, ⟨457, true, (84959/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [11, 55, 3, 62, 12, 42], ⟨347, false, (326089/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [12, 56, 4, 63, 67, 11], ⟨147, true, (15863/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [13, 57, 5, 64, 37, 58, 3], ⟨579, true, (23913/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [40, 57, 61, 62, 26, 8, 76], ⟨236, true, (47961/500000)⟩⟩, ⟨.polynomial 36, [6, 84, 75], ⟨24, true, (193127/500000)⟩⟩, ⟨.polynomial 37, [84, 83, 12], ⟨45, true, (177959/500000)⟩⟩, ⟨.polynomial 38, [85, 82, 4], ⟨14, true, (39113/125000)⟩⟩, ⟨.polynomial 39, [85, 81, 13], ⟨56, true, (164981/500000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (164981/500000)⟩, ⟨14, true, (39113/125000)⟩, ⟨45, true, (177959/500000)⟩, ⟨24, true, (193127/500000)⟩, ⟨236, true, (47961/500000)⟩, ⟨579, true, (23913/200000)⟩, ⟨147, true, (15863/125000)⟩, ⟨347, false, (326089/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [79, 22, 69], ⟨245, true, (29207/100000)⟩⟩, ⟨.polynomial 41, [79, 77, 18], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 42, [75, 13, 69], ⟨347, true, (165867/500000)⟩⟩, ⟨.polynomial 43, [73, 14, 66], ⟨136, true, (165867/500000)⟩⟩, ⟨.polynomial 44, [74, 30, 21], ⟨139, true, (324223/1000000)⟩⟩, ⟨.polynomial 5, [6, 84, 93, 85, 66], ⟨146, true, (135713/1000000)⟩⟩, ⟨.polynomial 54, [81, 36, 80, 74, 57], ⟨145, true, (127019/1000000)⟩⟩, ⟨.polynomial 6, [6, 71, 51, 75, 55], ⟨259, true, (190183/1000000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (190183/1000000)⟩, ⟨145, true, (127019/1000000)⟩, ⟨146, true, (135713/1000000)⟩, ⟨139, true, (324223/1000000)⟩, ⟨136, true, (165867/500000)⟩, ⟨347, true, (165867/500000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨245, true, (29207/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [82, 72, 3, 1, 55], ⟨149, true, (29327/200000)⟩⟩, ⟨.polynomial 48, [83, 72, 79, 3, 28], ⟨147, true, (126911/1000000)⟩⟩, ⟨.polynomial 55, [15, 13, 86, 12, 2, 97, 66], ⟨257, true, (58593/500000)⟩⟩, ⟨.polynomial 49, [75, 98, 2, 97, 79, 95, 59], ⟨79, true, (50547/500000)⟩⟩, ⟨.polynomial 17, [76, 85, 3, 83, 80, 8, 60], ⟨369, true, (173651/1000000)⟩⟩, ⟨.polynomial 20, [44, 30, 87, 89, 34, 38, 67], ⟨379, true, (110997/1000000)⟩⟩, ⟨.polynomial 56, [89, 31, 7, 0, 88, 19, 61], ⟨479, true, (181813/1000000)⟩⟩, ⟨.polynomial 24, [102, 99, 5], ⟨14, true, (312911/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (312911/1000000)⟩, ⟨479, true, (181813/1000000)⟩, ⟨379, true, (110997/1000000)⟩, ⟨369, true, (173651/1000000)⟩, ⟨79, true, (50547/500000)⟩, ⟨257, true, (58593/500000)⟩, ⟨147, true, (126911/1000000)⟩, ⟨149, true, (29327/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨14, true, (312911/1000000)⟩, ⟨479, true, (181813/1000000)⟩, ⟨379, true, (110997/1000000)⟩, ⟨369, true, (173651/1000000)⟩, ⟨79, true, (50547/500000)⟩, ⟨257, true, (58593/500000)⟩, ⟨147, true, (126911/1000000)⟩, ⟨149, true, (29327/200000)⟩, ⟨145, true, (127019/1000000)⟩, ⟨136, true, (165867/500000)⟩, ⟨347, true, (165867/500000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨245, true, (29207/100000)⟩, ⟨56, true, (164981/500000)⟩, ⟨45, true, (177959/500000)⟩, ⟨24, true, (193127/500000)⟩, ⟨236, true, (47961/500000)⟩, ⟨579, true, (23913/200000)⟩, ⟨347, false, (326089/500000)⟩, ⟨27, true, (123857/1000000)⟩, ⟨569, true, (117889/1000000)⟩, ⟨26, true, (100127/500000)⟩, ⟨56, false, (295527/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨248, true, (1839/15625)⟩, ⟨359, true, (241787/1000000)⟩, ⟨125, true, (66739/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 37, 47, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [13, 41], ⟨256, true, (53703/500000)⟩⟩, ⟨.polynomial 51, [65, 23], ⟨15, true, (117803/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨13, true, (117803/1000000)⟩⟩, ⟨.polynomial 32, [11], ⟨134, false, (872981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [46, 63, 71, 25, 1, 27, 0], ⟨136, false, (607207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [47, 64, 72, 26, 5, 65], ⟨146, true, (67857/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [47, 11, 71, 25, 68, 17, 51], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [47, 63, 11, 26, 21, 19, 55], ⟨457, true, (34089/200000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (34089/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨146, true, (67857/500000)⟩, ⟨136, false, (607207/1000000)⟩, ⟨134, false, (872981/1000000)⟩, ⟨13, true, (117803/1000000)⟩, ⟨15, true, (117803/1000000)⟩, ⟨256, true, (53703/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [48, 64, 12, 27, 21, 7, 28], ⟨567, true, (145621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [46, 58, 8, 68, 50, 48], ⟨56, false, (295507/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [45, 3, 66, 68, 26, 19, 13], ⟨367, true, (73291/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 20, 64, 80, 26, 79], ⟨26, true, (51109/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 18, 62, 22, 81, 27, 80], ⟨27, true, (1553/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [31, 60, 2, 66, 39, 61, 30], ⟨569, true, (23601/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 58, 3, 64, 10, 46], ⟨347, false, (325563/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 59, 4, 65, 69, 9], ⟨147, true, (127079/1000000)⟩⟩]
def state24 : List Endpoint := [⟨147, true, (127079/1000000)⟩, ⟨347, false, (325563/500000)⟩, ⟨569, true, (23601/200000)⟩, ⟨27, true, (1553/12500)⟩, ⟨26, true, (51109/250000)⟩, ⟨367, true, (73291/500000)⟩, ⟨56, false, (295507/500000)⟩, ⟨567, true, (145621/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 60, 5, 66, 42, 61, 2], ⟨579, true, (59809/500000)⟩⟩, ⟨.polynomial 36, [5, 84, 76], ⟨24, true, (97609/250000)⟩⟩, ⟨.polynomial 37, [84, 83, 10], ⟨45, true, (71289/200000)⟩⟩, ⟨.polynomial 38, [85, 82, 3], ⟨14, true, (313079/1000000)⟩⟩, ⟨.polynomial 39, [85, 81, 11], ⟨56, true, (331621/1000000)⟩⟩, ⟨.polynomial 58, [80, 20, 70], ⟨245, true, (146703/500000)⟩⟩, ⟨.polynomial 41, [80, 78, 15], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 42, [76, 12, 70], ⟨347, true, (166291/500000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (166291/500000)⟩, ⟨129, true, (61593/200000)⟩, ⟨245, true, (146703/500000)⟩, ⟨56, true, (331621/1000000)⟩, ⟨14, true, (313079/1000000)⟩, ⟨45, true, (71289/200000)⟩, ⟨24, true, (97609/250000)⟩, ⟨579, true, (59809/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [74, 13, 68], ⟨136, true, (166291/500000)⟩⟩, ⟨.polynomial 44, [75, 27, 18], ⟨139, true, (162981/500000)⟩⟩, ⟨.polynomial 5, [6, 85, 93, 86, 68], ⟨146, true, (16967/125000)⟩⟩, ⟨.polynomial 54, [82, 34, 81, 75, 60], ⟨145, true, (15911/125000)⟩⟩, ⟨.polynomial 6, [6, 73, 55, 76, 58], ⟨259, true, (190589/1000000)⟩⟩, ⟨.polynomial 47, [83, 74, 3, 1, 58], ⟨149, true, (147063/1000000)⟩⟩, ⟨.polynomial 48, [84, 74, 80, 3, 25], ⟨147, true, (63541/500000)⟩⟩, ⟨.polynomial 55, [14, 13, 87, 12, 2, 97, 69], ⟨257, true, (117921/1000000)⟩⟩]
def state26 : List Endpoint := [⟨257, true, (117921/1000000)⟩, ⟨147, true, (63541/500000)⟩, ⟨149, true, (147063/1000000)⟩, ⟨259, true, (190589/1000000)⟩, ⟨145, true, (15911/125000)⟩, ⟨146, true, (16967/125000)⟩, ⟨139, true, (162981/500000)⟩, ⟨136, true, (166291/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨257, true, (117921/1000000)⟩, ⟨147, true, (63541/500000)⟩, ⟨149, true, (147063/1000000)⟩, ⟨145, true, (15911/125000)⟩, ⟨136, true, (166291/500000)⟩, ⟨347, true, (166291/500000)⟩, ⟨129, true, (61593/200000)⟩, ⟨245, true, (146703/500000)⟩, ⟨56, true, (331621/1000000)⟩, ⟨45, true, (71289/200000)⟩, ⟨24, true, (97609/250000)⟩, ⟨579, true, (59809/500000)⟩, ⟨347, false, (325563/500000)⟩, ⟨569, true, (23601/200000)⟩, ⟨27, true, (1553/12500)⟩, ⟨26, true, (51109/250000)⟩, ⟨56, false, (295507/500000)⟩, ⟨179, true, (24393/200000)⟩, ⟨479, true, (181813/1000000)⟩, ⟨236, true, (47961/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨248, true, (1839/15625)⟩, ⟨359, true, (241787/1000000)⟩, ⟨125, true, (66739/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨346, false, (297443/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 25, 33, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [42, 63, 2, 62, 45, 60, 27], ⟨79, true, (4049/40000)⟩⟩, ⟨.polynomial 17, [43, 51, 3, 49, 46, 5, 28], ⟨369, true, (174039/1000000)⟩⟩, ⟨.polynomial 20, [23, 19, 53, 55, 22, 20, 35], ⟨379, true, (22221/200000)⟩⟩, ⟨.polynomial 56, [55, 20, 6, 0, 54, 14, 29], ⟨479, true, (181949/1000000)⟩⟩, ⟨.polynomial 24, [67, 64, 5], ⟨14, true, (156541/500000)⟩⟩, ⟨.polynomial 57, [13, 43], ⟨256, true, (107947/1000000)⟩⟩, ⟨.polynomial 51, [67, 22], ⟨15, true, (58907/500000)⟩⟩, ⟨.polynomial 53, [0], ⟨13, true, (58907/500000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (58907/500000)⟩, ⟨15, true, (58907/500000)⟩, ⟨256, true, (107947/1000000)⟩, ⟨14, true, (156541/500000)⟩, ⟨479, true, (181949/1000000)⟩, ⟨379, true, (22221/200000)⟩, ⟨369, true, (174039/1000000)⟩, ⟨79, true, (4049/40000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [11], ⟨134, false, (109089/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 65, 73, 24, 1, 29, 0], ⟨136, false, (607009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [49, 66, 74, 25, 5, 67], ⟨146, true, (135737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [49, 11, 73, 25, 70, 17, 53], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [49, 65, 11, 26, 21, 19, 57], ⟨457, true, (17081/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [50, 66, 12, 27, 21, 7, 26], ⟨567, true, (73129/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [48, 60, 8, 70, 52, 50], ⟨56, false, (295499/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [47, 3, 68, 70, 34, 19, 13], ⟨367, true, (73391/500000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (73391/500000)⟩, ⟨56, false, (295499/500000)⟩, ⟨567, true, (73129/500000)⟩, ⟨457, true, (17081/100000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨146, true, (135737/1000000)⟩, ⟨136, false, (607009/1000000)⟩, ⟨134, false, (109089/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 5, 20, 66, 82, 26, 81], ⟨26, true, (206349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 18, 64, 22, 83, 27, 82], ⟨27, true, (15587/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [30, 62, 2, 68, 41, 63, 29], ⟨569, true, (118053/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [9, 60, 3, 66, 10, 48], ⟨347, false, (650867/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 61, 4, 67, 71, 9], ⟨147, true, (31781/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 62, 5, 68, 44, 63, 2], ⟨579, true, (59817/500000)⟩⟩, ⟨.polynomial 36, [5, 86, 78], ⟨24, true, (392349/1000000)⟩⟩, ⟨.polynomial 37, [86, 85, 10], ⟨45, true, (35681/100000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (35681/100000)⟩, ⟨24, true, (392349/1000000)⟩, ⟨579, true, (59817/500000)⟩, ⟨147, true, (31781/250000)⟩, ⟨347, false, (650867/1000000)⟩, ⟨569, true, (118053/1000000)⟩, ⟨27, true, (15587/125000)⟩, ⟨26, true, (206349/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [87, 84, 3], ⟨14, true, (78281/250000)⟩⟩, ⟨.polynomial 39, [87, 83, 11], ⟨56, true, (166129/500000)⟩⟩, ⟨.polynomial 58, [82, 20, 72], ⟨245, true, (293947/1000000)⟩⟩, ⟨.polynomial 41, [82, 80, 15], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 43, [75, 12, 69], ⟨136, true, (166391/500000)⟩⟩, ⟨.polynomial 44, [76, 26, 17], ⟨139, true, (163039/500000)⟩⟩, ⟨.polynomial 5, [5, 86, 94, 87, 69], ⟨146, true, (67871/500000)⟩⟩, ⟨.polynomial 54, [83, 33, 82, 76, 61], ⟨145, true, (15929/125000)⟩⟩]
def state30 : List Endpoint := [⟨145, true, (15929/125000)⟩, ⟨146, true, (67871/500000)⟩, ⟨139, true, (163039/500000)⟩, ⟨136, true, (166391/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨245, true, (293947/1000000)⟩, ⟨56, true, (166129/500000)⟩, ⟨14, true, (78281/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨145, true, (15929/125000)⟩, ⟨146, true, (67871/500000)⟩, ⟨139, true, (163039/500000)⟩, ⟨136, true, (166391/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨245, true, (293947/1000000)⟩, ⟨56, true, (166129/500000)⟩, ⟨45, true, (35681/100000)⟩, ⟨24, true, (392349/1000000)⟩, ⟨579, true, (59817/500000)⟩, ⟨347, false, (650867/1000000)⟩, ⟨569, true, (118053/1000000)⟩, ⟨27, true, (15587/125000)⟩, ⟨26, true, (206349/1000000)⟩, ⟨56, false, (295499/500000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨479, true, (181949/1000000)⟩, ⟨236, true, (47961/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨248, true, (1839/15625)⟩, ⟨359, true, (241787/1000000)⟩, ⟨125, true, (66739/200000)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 20, 28, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 6, [5, 39, 22, 42, 25], ⟨259, true, (190753/1000000)⟩⟩, ⟨.polynomial 47, [49, 40, 3, 1, 25], ⟨149, true, (147149/1000000)⟩⟩, ⟨.polynomial 55, [11, 10, 52, 9, 1, 62, 34], ⟨257, true, (14783/125000)⟩⟩, ⟨.polynomial 49, [42, 63, 1, 62, 45, 60, 28], ⟨79, true, (101251/1000000)⟩⟩, ⟨.polynomial 17, [43, 51, 2, 49, 46, 7, 29], ⟨369, true, (87063/500000)⟩⟩, ⟨.polynomial 20, [24, 20, 53, 55, 23, 21, 35], ⟨379, true, (111123/1000000)⟩⟩, ⟨.polynomial 56, [55, 21, 6, 0, 54, 15, 30], ⟨479, true, (181993/1000000)⟩⟩, ⟨.polynomial 57, [13, 42], ⟨256, true, (54077/500000)⟩⟩]
def state31 : List Endpoint := [⟨256, true, (54077/500000)⟩, ⟨479, true, (181993/1000000)⟩, ⟨379, true, (111123/1000000)⟩, ⟨369, true, (87063/500000)⟩, ⟨79, true, (101251/1000000)⟩, ⟨257, true, (14783/125000)⟩, ⟨149, true, (147149/1000000)⟩, ⟨259, true, (190753/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 51, [66, 22], ⟨15, true, (58909/500000)⟩⟩, ⟨.polynomial 53, [0], ⟨13, true, (58909/500000)⟩⟩, ⟨.polynomial 32, [10], ⟨134, false, (109071/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [47, 64, 72, 24, 1, 29, 0], ⟨136, false, (606903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [47, 9, 71, 24, 68, 16, 51], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [47, 63, 9, 25, 19, 5, 24], ⟨567, true, (36627/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [45, 57, 6, 67, 49, 47], ⟨56, false, (36937/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [44, 2, 65, 67, 32, 18, 10], ⟨367, true, (36707/250000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (36707/250000)⟩, ⟨56, false, (36937/62500)⟩, ⟨567, true, (36627/250000)⟩, ⟨179, true, (60987/500000)⟩, ⟨136, false, (606903/1000000)⟩, ⟨134, false, (109071/125000)⟩, ⟨13, true, (58909/500000)⟩, ⟨15, true, (58909/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [5, 17, 19, 63, 79, 24, 78], ⟨26, true, (103583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [27, 58, 1, 64, 38, 59, 26], ⟨569, true, (23613/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 56, 2, 62, 66, 19], ⟨147, true, (127147/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [7, 57, 3, 63, 40, 58, 1], ⟨579, true, (2991/25000)⟩⟩, ⟨.polynomial 36, [3, 81, 73], ⟨24, true, (196583/500000)⟩⟩, ⟨.polynomial 38, [81, 78, 2], ⟨14, true, (313147/1000000)⟩⟩, ⟨.polynomial 39, [81, 77, 8], ⟨56, true, (83127/250000)⟩⟩, ⟨.polynomial 43, [67, 7, 61], ⟨136, true, (83207/250000)⟩⟩]
def state33 : List Endpoint := [⟨136, true, (83207/250000)⟩, ⟨56, true, (83127/250000)⟩, ⟨14, true, (313147/1000000)⟩, ⟨24, true, (196583/500000)⟩, ⟨579, true, (2991/25000)⟩, ⟨147, true, (127147/1000000)⟩, ⟨569, true, (23613/200000)⟩, ⟨26, true, (103583/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨136, true, (83207/250000)⟩, ⟨56, true, (83127/250000)⟩, ⟨14, true, (313147/1000000)⟩, ⟨24, true, (196583/500000)⟩, ⟨579, true, (2991/25000)⟩, ⟨26, true, (103583/500000)⟩, ⟨56, false, (36937/62500)⟩, ⟨179, true, (60987/500000)⟩, ⟨479, true, (181993/1000000)⟩, ⟨379, true, (111123/1000000)⟩, ⟨149, true, (147149/1000000)⟩, ⟨236, true, (47961/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨248, true, (1839/15625)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 7, 9, 11, 17, 18, 22, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [34, 9, 7], ⟨139, true, (326097/1000000)⟩⟩, ⟨.polynomial 5, [3, 44, 51, 45, 27], ⟨146, true, (27149/200000)⟩⟩, ⟨.polynomial 54, [41, 12, 40, 34, 21], ⟨145, true, (127461/1000000)⟩⟩, ⟨.polynomial 47, [41, 32, 2, 0, 19], ⟨149, true, (29433/200000)⟩⟩, ⟨.polynomial 17, [33, 41, 0, 39, 36, 4, 21], ⟨369, true, (2721/15625)⟩⟩, ⟨.polynomial 20, [18, 12, 43, 45, 17, 13, 27], ⟨379, true, (13891/125000)⟩⟩, ⟨.polynomial 56, [45, 13, 3, 0, 44, 10, 22], ⟨479, true, (45501/250000)⟩⟩, ⟨.polynomial 59, [41, 1, 14], ⟨139, true, (163051/500000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (163051/500000)⟩, ⟨479, true, (45501/250000)⟩, ⟨379, true, (13891/125000)⟩, ⟨369, true, (2721/15625)⟩, ⟨149, true, (29433/200000)⟩, ⟨145, true, (127461/1000000)⟩, ⟨146, true, (27149/200000)⟩, ⟨139, true, (326097/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [9, 33], ⟨256, true, (21647/200000)⟩⟩, ⟨.polynomial 51, [56, 15], ⟨15, true, (5891/50000)⟩⟩, ⟨.polynomial 53, [0], ⟨13, true, (5891/50000)⟩⟩, ⟨.polynomial 32, [8], ⟨134, false, (872539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [38, 55, 62, 17, 1, 24, 0], ⟨136, false, (303441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [36, 46, 4, 56, 38, 37], ⟨56, false, (590989/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [35, 21, 54, 56, 25, 14, 9], ⟨367, true, (146839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [3, 13, 15, 52, 67, 18, 66], ⟨26, true, (207497/1000000)⟩⟩]
def state35 : List Endpoint := [⟨26, true, (207497/1000000)⟩, ⟨367, true, (146839/1000000)⟩, ⟨56, false, (590989/1000000)⟩, ⟨136, false, (303441/500000)⟩, ⟨134, false, (872539/1000000)⟩, ⟨13, true, (5891/50000)⟩, ⟨15, true, (5891/50000)⟩, ⟨256, true, (21647/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [3, 44, 1, 50, 54, 14], ⟨147, true, (7947/62500)⟩⟩, ⟨.polynomial 36, [1, 67, 60], ⟨24, true, (393497/1000000)⟩⟩, ⟨.polynomial 38, [67, 64, 1], ⟨14, true, (4893/15625)⟩⟩, ⟨.polynomial 42, [56, 4, 50], ⟨347, true, (332839/1000000)⟩⟩, ⟨.polynomial 43, [54, 5, 48], ⟨136, true, (332839/1000000)⟩⟩, ⟨.polynomial 5, [2, 64, 71, 65, 47], ⟨146, true, (67873/500000)⟩⟩, ⟨.polynomial 54, [61, 18, 60, 54, 41], ⟨145, true, (63733/500000)⟩⟩, ⟨.polynomial 47, [61, 52, 15, 0, 39], ⟨149, true, (147169/1000000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (147169/1000000)⟩, ⟨145, true, (63733/500000)⟩, ⟨146, true, (67873/500000)⟩, ⟨136, true, (332839/1000000)⟩, ⟨347, true, (332839/1000000)⟩, ⟨14, true, (4893/15625)⟩, ⟨24, true, (393497/1000000)⟩, ⟨147, true, (7947/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 17, [53, 61, 0, 59, 56, 3, 41], ⟨369, true, (174149/1000000)⟩⟩, ⟨.polynomial 20, [38, 32, 63, 65, 37, 18, 47], ⟨379, true, (11113/100000)⟩⟩, ⟨.polynomial 59, [60, 0, 33], ⟨139, true, (40763/125000)⟩⟩, ⟨.polynomial 51, [74, 13], ⟨15, true, (117821/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨13, true, (117821/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨134, false, (436267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [56, 73, 80, 14, 1, 42, 0], ⟨136, false, (303439/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [52, 38, 71, 73, 42, 10, 6], ⟨367, true, (146841/1000000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (146841/1000000)⟩, ⟨136, false, (303439/500000)⟩, ⟨134, false, (436267/500000)⟩, ⟨13, true, (117821/1000000)⟩, ⟨15, true, (117821/1000000)⟩, ⟨139, true, (40763/125000)⟩, ⟨379, true, (11113/100000)⟩, ⟨369, true, (174149/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨367, true, (146841/1000000)⟩, ⟨136, false, (303439/500000)⟩, ⟨134, false, (436267/500000)⟩, ⟨139, true, (40763/125000)⟩, ⟨149, true, (147169/1000000)⟩, ⟨146, true, (67873/500000)⟩, ⟨136, true, (332839/1000000)⟩, ⟨347, true, (332839/1000000)⟩, ⟨24, true, (393497/1000000)⟩, ⟨147, true, (7947/62500)⟩, ⟨179, true, (60987/500000)⟩, ⟨236, true, (47961/500000)⟩, ⟨248, true, (1839/15625)⟩, ⟨247, false, (118289/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (169643/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨345, false, (1510758081/3125000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 5, 8, 10, 11, 12, 14, 15, 39, 43, 46, 47, 48, 49, 50, 51, 52, 53, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 80, 81, 82, 83, 84] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 5, 6, 29, 41, 8, 40], ⟨26, true, (51907/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [3, 10, 27, 8, 19, 16], ⟨457, false, (364227/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [3, 23, 2, 28, 32, 7], ⟨147, true, (127153/1000000)⟩⟩, ⟨.polynomial 36, [2, 42, 38], ⟨24, true, (98407/250000)⟩⟩, ⟨.polynomial 43, [30, 4, 25], ⟨136, true, (332841/1000000)⟩⟩, ⟨.polynomial 54, [36, 9, 35, 30, 22], ⟨145, true, (31867/250000)⟩⟩, ⟨.polynomial 47, [36, 28, 9, 0, 20], ⟨149, true, (14717/100000)⟩⟩, ⟨.polynomial 60, [45, 23, 44, 30, 5], ⟨78, true, (57277/500000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (57277/500000)⟩, ⟨149, true, (14717/100000)⟩, ⟨145, true, (31867/250000)⟩, ⟨136, true, (332841/1000000)⟩, ⟨24, true, (98407/250000)⟩, ⟨147, true, (127153/1000000)⟩, ⟨457, false, (364227/1000000)⟩, ⟨26, true, (51907/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 17, [30, 37, 1, 35, 33, 3, 23], ⟨369, true, (3483/20000)⟩⟩, ⟨.polynomial 32, [3], ⟨134, false, (218133/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [29, 20, 42, 44, 21, 5, 1], ⟨367, true, (73421/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [1, 16, 6, 40, 52, 7, 51], ⟨26, true, (207679/1000000)⟩⟩, ⟨.polynomial 36, [0, 51, 47], ⟨24, true, (393679/1000000)⟩⟩, ⟨.polynomial 42, [42, 2, 37], ⟨347, true, (166421/500000)⟩⟩, ⟨.polynomial 61, [50, 26, 34, 1, 6, 49, 27], ⟨68, true, (49211/500000)⟩⟩]
def state39 : List Endpoint := [⟨68, true, (49211/500000)⟩, ⟨347, true, (166421/500000)⟩, ⟨24, true, (393679/1000000)⟩, ⟨26, true, (207679/1000000)⟩, ⟨367, true, (73421/500000)⟩, ⟨134, false, (218133/250000)⟩, ⟨369, true, (3483/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-166421/500000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-67873/500000),[])]
def factor5 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-127153/1000000),[])]
def factor6 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-49211/500000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
def factor14 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (166421/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((166421/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (67873/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((67873/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (127153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((127153/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (49211/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((49211/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((105881/200000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((154939/250000),(220/251)), ((268209/1000000),(740749/1000000)), ((31/251),(241291/500000)), ((26693/100000),(374671/500000)), ((698711/1000000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((35091/50000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((262893/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((370523/1000000),(220/251)), ((18377/125000),(740749/1000000)), ((31/251),(120487/200000)), ((266189/1000000),(374671/500000)), ((687239/1000000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((13881/20000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(687239/1000000)⟩, ⟨1,3,true,(262893/500000)⟩, ⟨2,13,true,(13881/20000)⟩, ⟨3,8,false,(120487/200000)⟩, ⟨4,7,false,(740749/1000000)⟩, ⟨5,9,false,(374671/500000)⟩, ⟨6,7,true,(18377/125000)⟩, ⟨7,9,true,(266189/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((13009/25000),(220/251)), ((105881/200000),(220/251)), ((262893/500000),(220/251)), ((262893/500000),(220/251)), ((606597/1000000),(220/251)), ((5443/31250),(740749/1000000)), ((31/251),(241291/500000)), ((266189/1000000),(374671/500000)), ((13881/20000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((13881/20000),1)]
def cutGroup1 : List Cut := [⟨8,8,false,(241291/500000)⟩, ⟨9,6,true,(606597/1000000)⟩, ⟨10,7,true,(5443/31250)⟩, ⟨11,5,true,(262893/500000)⟩, ⟨12,2,true,(13009/25000)⟩, ⟨13,4,true,(262893/500000)⟩, ⟨0,10,true,(13881/20000)⟩, ⟨1,3,true,(105881/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((262893/500000),(220/251)), ((105881/200000),(220/251)), ((105881/200000),(220/251)), ((105881/200000),(220/251)), ((307379/500000),(220/251)), ((25781/100000),(740749/1000000)), ((31/251),(241291/500000)), ((66659/250000),(374671/500000)), ((698711/1000000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((698711/1000000),1)]
def cutGroup2 : List Cut := [⟨2,13,true,(698711/1000000)⟩, ⟨7,9,true,(66659/250000)⟩, ⟨14,7,true,(25781/100000)⟩, ⟨9,6,true,(307379/500000)⟩, ⟨11,5,true,(105881/200000)⟩, ⟨12,2,true,(262893/500000)⟩, ⟨13,4,true,(105881/200000)⟩, ⟨0,10,true,(698711/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨1,3,true,(265889/500000)⟩, ⟨2,13,true,(35091/50000)⟩, ⟨7,9,true,(26693/100000)⟩, ⟨14,7,true,(268209/1000000)⟩, ⟨9,6,true,(154939/250000)⟩, ⟨11,5,true,(265889/500000)⟩, ⟨12,2,true,(105881/200000)⟩, ⟨13,4,true,(265889/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  exact coordinate_bounds p hbox hs hstate39


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-5759025495709/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((44169645569/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((63603793/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-30570904707/171875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-925174090663/69025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((735585887757/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-4745642489/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-685707137757/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (5,7,2) true) :: (Bracket.fact (7,9,0) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨458, false, (97833917/251000000)⟩, ⟨145, false, (234111/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (1189651133/12600200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (97833917/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((97833917/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (234111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((234111/500000))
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
    cap_seed hs (3,4,9) true (10412339939/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10412339939/12600200000))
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
    cap_seed hs (3,4,5) true (234666545403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234666545403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,5) true (41376342459429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41376342459429/62750000000000))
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
    cap_seed hs (0,4,9) true (26021617691/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26021617691/31500500000))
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
    cap_seed hs (0,4,5) true (41376342459429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41376342459429/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (558181/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((558181/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265333454597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265333454597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21373657540571/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21373657540571/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (66477109/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-66477109/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (1189651133/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-1189651133/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 7 9
def clause : Clause := [[(-1,[27, 359]), (-1,[279, 35]), (-1,[79, 235]), (1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(1,[257, 49]), (-1,[579, 24]), (-1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 65, 49], ⟨24, true, (56083/200000)⟩⟩, ⟨.polynomial 1, [10, 50, 29], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [8, 38, 32], ⟨346, false, (141667/500000)⟩⟩, ⟨.polynomial 3, [75, 53, 74, 58, 22], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [76, 39, 72, 56, 20], ⟨235, true, (103749/1000000)⟩⟩, ⟨.polynomial 5, [1, 43, 57, 46, 8], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 5, [2, 44, 58, 47, 17], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 6, [73, 56, 72, 57, 26], ⟨146, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (103749/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨346, false, (141667/500000)⟩, ⟨126, false, (138099/200000)⟩, ⟨24, true, (56083/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [59, 32, 54, 37, 9], ⟨259, true, (12307/100000)⟩⟩, ⟨.polynomial 8, [51, 33, 46, 38, 10], ⟨359, true, (160819/1000000)⟩⟩, ⟨.polynomial 9, [81, 51, 76, 6, 19], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [61, 35, 55, 42, 19], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 11, [62, 34, 57, 4, 10], ⟨147, true, (22227/200000)⟩⟩, ⟨.polynomial 12, [50, 56, 37, 66, 3, 58, 15], ⟨257, true, (21147/200000)⟩⟩, ⟨.polynomial 13, [81, 57, 77, 61, 78, 5, 31], ⟨457, true, (27511/250000)⟩⟩, ⟨.polynomial 14, [14, 51, 64, 83, 80, 10, 21], ⟨26, true, (45271/250000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (45271/250000)⟩, ⟨457, true, (27511/250000)⟩, ⟨257, true, (21147/200000)⟩, ⟨147, true, (22227/200000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨359, true, (160819/1000000)⟩, ⟨259, true, (12307/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [85, 6, 59, 84, 72, 11, 33], ⟨357, true, (64167/500000)⟩⟩, ⟨.polynomial 16, [66, 0, 44, 12, 65, 53, 23], ⟨267, true, (12659/125000)⟩⟩, ⟨.polynomial 17, [42, 58, 6, 54, 47, 52, 19], ⟨369, true, (19463/200000)⟩⟩, ⟨.polynomial 18, [14, 11, 55, 69, 73, 50, 24], ⟨256, true, (12783/125000)⟩⟩, ⟨.polynomial 19, [62, 42, 51, 52, 57, 47, 25], ⟨567, true, (99013/1000000)⟩⟩, ⟨.polynomial 20, [20, 44, 72, 77, 88, 64, 39], ⟨479, true, (113003/1000000)⟩⟩, ⟨.polynomial 21, [16, 43, 63, 65, 18, 0, 31], ⟨379, true, (98753/1000000)⟩⟩, ⟨.polynomial 22, [7, 88, 72], ⟨24, true, (91771/250000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (91771/250000)⟩, ⟨379, true, (98753/1000000)⟩, ⟨479, true, (113003/1000000)⟩, ⟨567, true, (99013/1000000)⟩, ⟨256, true, (12783/125000)⟩, ⟨369, true, (19463/200000)⟩, ⟨267, true, (12659/125000)⟩, ⟨357, true, (64167/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [93, 87, 10], ⟨25, true, (58347/200000)⟩⟩, ⟨.polynomial 24, [89, 88, 10], ⟨45, true, (74011/250000)⟩⟩, ⟨.polynomial 25, [90, 86, 13], ⟨14, true, (59427/200000)⟩⟩, ⟨.polynomial 26, [90, 85, 6], ⟨56, true, (285013/1000000)⟩⟩, ⟨.polynomial 27, [77, 8, 58], ⟨245, true, (36033/125000)⟩⟩, ⟨.polynomial 28, [78, 11, 56], ⟨247, true, (35909/125000)⟩⟩, ⟨.polynomial 29, [75, 12, 52], ⟨126, true, (35909/125000)⟩⟩, ⟨.polynomial 30, [4, 46], ⟨15, true, (105613/1000000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (105613/1000000)⟩, ⟨126, true, (35909/125000)⟩, ⟨247, true, (35909/125000)⟩, ⟨245, true, (36033/125000)⟩, ⟨56, true, (285013/1000000)⟩, ⟨14, true, (59427/200000)⟩, ⟨45, true, (74011/250000)⟩, ⟨25, true, (58347/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [26], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 32, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 33, [76], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [54, 84, 100, 19, 106, 44], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [55, 85, 101, 20, 25, 3, 41], ⟨136, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 86, 102, 21, 10, 87], ⟨146, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [57, 87, 103, 22, 100, 29, 67], ⟨569, true, (24263/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [57, 25, 102, 108, 98, 83, 63], ⟨179, true, (118069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (118069/1000000)⟩, ⟨569, true, (24263/250000)⟩, ⟨146, true, (133587/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (118069/1000000)⟩, ⟨569, true, (24263/250000)⟩, ⟨146, true, (133587/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩, ⟨15, true, (105613/1000000)⟩, ⟨126, true, (35909/125000)⟩, ⟨247, true, (35909/125000)⟩, ⟨245, true, (36033/125000)⟩, ⟨56, true, (285013/1000000)⟩, ⟨45, true, (74011/250000)⟩, ⟨25, true, (58347/200000)⟩, ⟨24, true, (91771/250000)⟩, ⟨379, true, (98753/1000000)⟩, ⟨256, true, (12783/125000)⟩, ⟨369, true, (19463/200000)⟩, ⟨267, true, (12659/125000)⟩, ⟨257, true, (21147/200000)⟩, ⟨147, true, (22227/200000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (103749/1000000)⟩, ⟨346, false, (141667/500000)⟩, ⟨458, false, (97833917/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 26, 27, 33, 34, 35, 37, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 89, 90, 92, 96, 97, 98, 99, 100, 101, 103, 104, 105, 108, 109, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [41, 62, 68, 78, 13, 11, 50], ⟨457, true, (39339/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [42, 63, 69, 79, 13, 18, 2], ⟨567, true, (16033/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, false⟩, [41, 1, 76, 77, 39, 28], ⟨478, false, (595559/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [41, 24, 75, 78, 83, 26, 10], ⟨237, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [41, 52, 73, 80, 84, 27, 71], ⟨236, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [39, 56, 22, 70, 47, 44], ⟨56, false, (293967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 8, 15, 71, 73, 63, 28], ⟨368, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [11, 52, 26, 70, 73, 9], ⟨147, true, (122617/1000000)⟩⟩]
def state5 : List Endpoint := [⟨147, true, (122617/1000000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (293967/500000)⟩, ⟨236, true, (5927/62500)⟩, ⟨237, true, (12083/125000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨567, true, (16033/125000)⟩, ⟨457, true, (39339/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [40, 8, 70, 71, 3, 62, 26], ⟨367, true, (12499/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [40, 60, 64, 68, 89, 24, 23], ⟨26, true, (18669/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [41, 61, 65, 69, 6, 20, 30], ⟨267, true, (136231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [41, 3, 64, 69, 91, 26, 90], ⟨27, true, (122081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [42, 4, 65, 70, 42], ⟨347, false, (330439/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [0, 62, 4, 72, 69, 65, 60], ⟨156, true, (80179/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [17, 59, 5, 67, 44, 39], ⟨347, false, (652877/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [18, 60, 6, 68, 75, 17], ⟨147, true, (62961/500000)⟩⟩]
def state6 : List Endpoint := [⟨147, true, (62961/500000)⟩, ⟨347, false, (652877/1000000)⟩, ⟨156, true, (80179/500000)⟩, ⟨347, false, (330439/500000)⟩, ⟨27, true, (122081/1000000)⟩, ⟨267, true, (136231/1000000)⟩, ⟨26, true, (18669/100000)⟩, ⟨367, true, (12499/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [19, 61, 7, 69, 72, 2], ⟨157, true, (13143/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [14, 61, 65, 66, 40, 13, 84], ⟨236, true, (5993/62500)⟩⟩, ⟨.polynomial 34, [84, 50], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 0, [9, 95, 84], ⟨24, true, (37269/100000)⟩⟩, ⟨.polynomial 35, [95, 94, 19], ⟨45, true, (85839/250000)⟩⟩, ⟨.polynomial 36, [96, 93, 5], ⟨14, true, (155961/500000)⟩⟩, ⟨.polynomial 37, [96, 92, 20], ⟨56, true, (39283/125000)⟩⟩, ⟨.polynomial 38, [88, 12, 72], ⟨247, true, (322231/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (322231/1000000)⟩, ⟨56, true, (39283/125000)⟩, ⟨14, true, (155961/500000)⟩, ⟨45, true, (85839/250000)⟩, ⟨24, true, (37269/100000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (5993/62500)⟩, ⟨157, true, (13143/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [87, 13, 69], ⟨126, true, (322231/1000000)⟩⟩, ⟨.polynomial 40, [88, 87, 25], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 41, [85, 17, 75], ⟨347, true, (31099/100000)⟩⟩, ⟨.polynomial 42, [80, 18, 72], ⟨136, true, (31099/100000)⟩⟩, ⟨.polynomial 43, [81, 44, 28], ⟨139, true, (154911/500000)⟩⟩, ⟨.polynomial 3, [109, 95, 108, 52, 72], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 5, [0, 87, 97, 90, 58], ⟨234, true, (21621/200000)⟩⟩, ⟨.polynomial 5, [1, 88, 98, 91, 66], ⟨138, true, (113021/1000000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨139, true, (154911/500000)⟩, ⟨136, true, (31099/100000)⟩, ⟨347, true, (31099/100000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨126, true, (322231/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨138, true, (113021/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨139, true, (154911/500000)⟩, ⟨136, true, (31099/100000)⟩, ⟨347, true, (31099/100000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨126, true, (322231/1000000)⟩, ⟨247, true, (322231/1000000)⟩, ⟨56, true, (39283/125000)⟩, ⟨14, true, (155961/500000)⟩, ⟨45, true, (85839/250000)⟩, ⟨24, true, (37269/100000)⟩, ⟨249, true, (24029/62500)⟩, ⟨236, true, (5993/62500)⟩, ⟨157, true, (13143/125000)⟩, ⟨347, false, (652877/1000000)⟩, ⟨156, true, (80179/500000)⟩, ⟨27, true, (122081/1000000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (293967/500000)⟩, ⟨237, true, (12083/125000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨136, false, (152803/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (105613/1000000)⟩, ⟨245, true, (36033/125000)⟩, ⟨235, true, (103749/1000000)⟩, ⟨346, false, (141667/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 25, 26, 28, 29, 32, 35, 37, 38, 40, 43, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [57, 19, 56, 0, 24], ⟨358, true, (99759/1000000)⟩⟩, ⟨.polynomial 6, [11, 66, 75, 67, 47], ⟨146, true, (6779/50000)⟩⟩, ⟨.polynomial 45, [13, 51, 29, 54, 28], ⟨59, true, (136451/1000000)⟩⟩, ⟨.polynomial 7, [31, 52, 67, 55, 29], ⟨259, true, (19113/100000)⟩⟩, ⟨.polynomial 8, [65, 53, 61, 56, 30], ⟨359, true, (9843/40000)⟩⟩, ⟨.polynomial 46, [65, 54, 8, 59, 30], ⟨149, true, (142589/1000000)⟩⟩, ⟨.polynomial 47, [66, 54, 61, 4, 30], ⟨147, true, (63113/500000)⟩⟩, ⟨.polynomial 48, [15, 4, 69, 18, 20, 79, 52], ⟨479, true, (8091/50000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (8091/50000)⟩, ⟨147, true, (63113/500000)⟩, ⟨149, true, (142589/1000000)⟩, ⟨359, true, (9843/40000)⟩, ⟨259, true, (19113/100000)⟩, ⟨59, true, (136451/1000000)⟩, ⟨146, true, (6779/50000)⟩, ⟨358, true, (99759/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [57, 81, 2, 80, 60, 78, 34], ⟨79, true, (19973/200000)⟩⟩, ⟨.polynomial 12, [66, 71, 58, 30, 4, 72, 40], ⟨257, true, (117719/1000000)⟩⟩, ⟨.polynomial 14, [22, 66, 75, 85, 84, 39, 45], ⟨26, true, (199369/1000000)⟩⟩, ⟨.polynomial 17, [60, 70, 5, 67, 63, 15, 37], ⟨369, true, (166117/1000000)⟩⟩, ⟨.polynomial 50, [13, 29, 78, 68, 14, 65, 46], ⟨256, true, (104881/1000000)⟩⟩, ⟨.polynomial 21, [14, 36, 73, 75, 15, 5, 50], ⟨379, true, (108151/1000000)⟩⟩, ⟨.polynomial 22, [3, 88, 79], ⟨24, true, (385369/1000000)⟩⟩, ⟨.polynomial 25, [88, 85, 8], ⟨14, true, (156113/500000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (156113/500000)⟩, ⟨24, true, (385369/1000000)⟩, ⟨379, true, (108151/1000000)⟩, ⟨256, true, (104881/1000000)⟩, ⟨369, true, (166117/1000000)⟩, ⟨26, true, (199369/1000000)⟩, ⟨257, true, (117719/1000000)⟩, ⟨79, true, (19973/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [81, 3, 69], ⟨245, true, (290881/1000000)⟩⟩, ⟨.polynomial 51, [88, 37], ⟨15, true, (59327/500000)⟩⟩, ⟨.polynomial 31, [19], ⟨123, true, (21621/200000)⟩⟩, ⟨.polynomial 52, [1], ⟨13, true, (59327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [66, 85, 94, 9, 0, 1, 54], ⟨136, false, (609659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [67, 86, 95, 10, 5, 87], ⟨146, true, (135621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [68, 87, 96, 11, 19, 18, 74], ⟨569, true, (56041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [68, 13, 95, 41, 92, 29, 72], ⟨179, true, (15181/125000)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨569, true, (56041/500000)⟩, ⟨146, true, (135621/1000000)⟩, ⟨136, false, (609659/1000000)⟩, ⟨13, true, (59327/500000)⟩, ⟨123, true, (21621/200000)⟩, ⟨15, true, (59327/500000)⟩, ⟨245, true, (290881/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [68, 86, 15, 42, 35, 7, 76], ⟨457, true, (20973/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [69, 87, 16, 43, 34, 12, 2], ⟨567, true, (140239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [67, 19, 96, 99, 103, 27, 7], ⟨237, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [65, 80, 14, 92, 72, 69], ⟨56, false, (587813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 6, 35, 93, 95, 86, 28], ⟨368, true, (23781/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [65, 5, 91, 92, 43, 33, 17], ⟨367, true, (14199/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 83, 86, 89, 3, 38, 20], ⟨267, true, (145573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 24, 86, 36, 108, 16, 107], ⟨27, true, (124021/1000000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (124021/1000000)⟩, ⟨267, true, (145573/1000000)⟩, ⟨367, true, (14199/100000)⟩, ⟨368, true, (23781/250000)⟩, ⟨56, false, (587813/1000000)⟩, ⟨237, true, (96731/1000000)⟩, ⟨567, true, (140239/1000000)⟩, ⟨457, true, (20973/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨27, true, (124021/1000000)⟩, ⟨267, true, (145573/1000000)⟩, ⟨367, true, (14199/100000)⟩, ⟨368, true, (23781/250000)⟩, ⟨56, false, (587813/1000000)⟩, ⟨237, true, (96731/1000000)⟩, ⟨567, true, (140239/1000000)⟩, ⟨457, true, (20973/125000)⟩, ⟨179, true, (15181/125000)⟩, ⟨146, true, (135621/1000000)⟩, ⟨136, false, (609659/1000000)⟩, ⟨15, true, (59327/500000)⟩, ⟨24, true, (385369/1000000)⟩, ⟨379, true, (108151/1000000)⟩, ⟨147, true, (63113/500000)⟩, ⟨149, true, (142589/1000000)⟩, ⟨359, true, (9843/40000)⟩, ⟨358, true, (99759/1000000)⟩, ⟨234, true, (21621/200000)⟩, ⟨347, true, (31099/100000)⟩, ⟨249, true, (24029/62500)⟩, ⟨157, true, (13143/125000)⟩, ⟨347, false, (652877/1000000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨346, false, (141667/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 17, 18, 25, 26, 27, 31, 33, 37, 45, 47, 48, 54, 57, 58, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [29, 14, 49, 19, 16, 46, 43], ⟨579, true, (28761/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [23, 46, 3, 54, 52, 49, 22], ⟨156, true, (169751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [24, 47, 4, 55, 18, 48, 1], ⟨569, true, (23589/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [13, 45, 5, 52, 32, 29], ⟨347, false, (652307/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 46, 6, 53, 58, 13], ⟨147, true, (126553/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 47, 7, 54, 56, 3], ⟨157, true, (26711/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 48, 8, 55, 22, 49, 3], ⟨579, true, (24031/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [30, 48, 51, 52, 25, 12, 68], ⟨236, true, (95941/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (95941/1000000)⟩, ⟨579, true, (24031/200000)⟩, ⟨157, true, (26711/250000)⟩, ⟨147, true, (126553/1000000)⟩, ⟨347, false, (652307/1000000)⟩, ⟨569, true, (23589/200000)⟩, ⟨156, true, (169751/1000000)⟩, ⟨579, true, (28761/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [75, 74, 15], ⟨45, true, (44223/125000)⟩⟩, ⟨.polynomial 36, [76, 73, 4], ⟨14, true, (312553/1000000)⟩⟩, ⟨.polynomial 37, [76, 72, 16], ⟨56, true, (326239/1000000)⟩⟩, ⟨.polynomial 38, [70, 12, 56], ⟨247, true, (331573/1000000)⟩⟩, ⟨.polynomial 40, [69, 68, 20], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 41, [66, 15, 58], ⟨347, true, (32799/100000)⟩⟩, ⟨.polynomial 42, [63, 16, 56], ⟨136, true, (32799/100000)⟩⟩, ⟨.polynomial 43, [64, 28, 23], ⟨139, true, (322599/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (322599/1000000)⟩, ⟨136, true, (32799/100000)⟩, ⟨347, true, (32799/100000)⟩, ⟨129, true, (38431/125000)⟩, ⟨247, true, (331573/1000000)⟩, ⟨56, true, (326239/1000000)⟩, ⟨14, true, (312553/1000000)⟩, ⟨45, true, (44223/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [87, 76, 86, 34, 56], ⟨123, true, (108109/1000000)⟩⟩, ⟨.polynomial 4, [88, 34, 86, 78, 54], ⟨235, true, (839/8000)⟩⟩, ⟨.polynomial 5, [1, 70, 79, 72, 45], ⟨234, true, (10811/100000)⟩⟩, ⟨.polynomial 5, [2, 71, 80, 73, 53], ⟨138, true, (56513/500000)⟩⟩, ⟨.polynomial 44, [71, 23, 70, 0, 30], ⟨358, true, (2501/25000)⟩⟩, ⟨.polynomial 6, [11, 80, 89, 81, 61], ⟨146, true, (27133/200000)⟩⟩, ⟨.polynomial 53, [77, 37, 76, 68, 50], ⟨145, true, (25249/200000)⟩⟩, ⟨.polynomial 45, [14, 66, 34, 69, 48], ⟨59, true, (4487/31250)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (4487/31250)⟩, ⟨145, true, (25249/200000)⟩, ⟨146, true, (27133/200000)⟩, ⟨358, true, (2501/25000)⟩, ⟨138, true, (56513/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨235, true, (839/8000)⟩, ⟨123, true, (108109/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [78, 67, 8, 1, 48], ⟨149, true, (146003/1000000)⟩⟩, ⟨.polynomial 47, [79, 67, 74, 3, 35], ⟨147, true, (791/6250)⟩⟩, ⟨.polynomial 48, [14, 2, 82, 17, 46, 92, 65], ⟨479, true, (337/2000)⟩⟩, ⟨.polynomial 49, [70, 94, 2, 93, 73, 91, 52], ⟨79, true, (50451/500000)⟩⟩, ⟨.polynomial 14, [40, 78, 87, 97, 96, 10, 58], ⟨26, true, (40421/200000)⟩⟩, ⟨.polynomial 17, [72, 82, 4, 79, 75, 14, 54], ⟨369, true, (172321/1000000)⟩⟩, ⟨.polynomial 50, [11, 28, 90, 80, 13, 77, 59], ⟨256, true, (21209/200000)⟩⟩, ⟨.polynomial 21, [12, 39, 85, 87, 14, 4, 63], ⟨379, true, (109399/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (109399/1000000)⟩, ⟨256, true, (21209/200000)⟩, ⟨369, true, (172321/1000000)⟩, ⟨26, true, (40421/200000)⟩, ⟨79, true, (50451/500000)⟩, ⟨479, true, (337/2000)⟩, ⟨147, true, (791/6250)⟩, ⟨149, true, (146003/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [87, 40, 9, 0, 86, 25, 56], ⟨479, true, (90903/500000)⟩⟩, ⟨.polynomial 22, [4, 101, 92], ⟨24, true, (77621/200000)⟩⟩, ⟨.polynomial 25, [101, 98, 8], ⟨14, true, (3907/12500)⟩⟩, ⟨.polynomial 27, [94, 4, 82], ⟨245, true, (58409/200000)⟩⟩, ⟨.polynomial 55, [25, 75], ⟨256, true, (21239/200000)⟩⟩, ⟨.polynomial 51, [102, 41], ⟨15, true, (118687/1000000)⟩⟩, ⟨.polynomial 56, [26, 71], ⟨257, true, (58927/500000)⟩⟩, ⟨.polynomial 31, [20], ⟨123, true, (10811/100000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (10811/100000)⟩, ⟨257, true, (58927/500000)⟩, ⟨15, true, (118687/1000000)⟩, ⟨256, true, (21239/200000)⟩, ⟨245, true, (58409/200000)⟩, ⟨14, true, (3907/12500)⟩, ⟨24, true, (77621/200000)⟩, ⟨479, true, (90903/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨123, true, (10811/100000)⟩, ⟨257, true, (58927/500000)⟩, ⟨15, true, (118687/1000000)⟩, ⟨256, true, (21239/200000)⟩, ⟨245, true, (58409/200000)⟩, ⟨14, true, (3907/12500)⟩, ⟨24, true, (77621/200000)⟩, ⟨479, true, (90903/500000)⟩, ⟨379, true, (109399/1000000)⟩, ⟨369, true, (172321/1000000)⟩, ⟨26, true, (40421/200000)⟩, ⟨79, true, (50451/500000)⟩, ⟨147, true, (791/6250)⟩, ⟨149, true, (146003/1000000)⟩, ⟨145, true, (25249/200000)⟩, ⟨358, true, (2501/25000)⟩, ⟨138, true, (56513/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨235, true, (839/8000)⟩, ⟨136, true, (32799/100000)⟩, ⟨347, true, (32799/100000)⟩, ⟨129, true, (38431/125000)⟩, ⟨247, true, (331573/1000000)⟩, ⟨56, true, (326239/1000000)⟩, ⟨45, true, (44223/125000)⟩, ⟨236, true, (95941/1000000)⟩, ⟨579, true, (24031/200000)⟩, ⟨157, true, (26711/250000)⟩, ⟨347, false, (652307/1000000)⟩, ⟨569, true, (23589/200000)⟩, ⟨27, true, (124021/1000000)⟩, ⟨368, true, (23781/250000)⟩, ⟨359, true, (9843/40000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨346, false, (141667/500000)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨345, false, (234666545403/500000000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 40, 43, 56, 63, 64, 65, 66, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [2], ⟨13, true, (118687/1000000)⟩⟩, ⟨.polynomial 32, [15], ⟨134, false, (174751/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [49, 67, 76, 12, 1, 2, 0], ⟨136, false, (607653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [50, 68, 77, 13, 8, 69], ⟨146, true, (67833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [50, 5, 76, 34, 73, 25, 54], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [50, 67, 16, 35, 29, 9, 58], ⟨457, true, (170029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [51, 68, 17, 36, 29, 9, 35], ⟨567, true, (3607/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [50, 1, 79, 80, 84, 24, 25], ⟨237, true, (19361/200000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (19361/200000)⟩, ⟨567, true, (3607/25000)⟩, ⟨457, true, (170029/1000000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨146, true, (67833/500000)⟩, ⟨136, false, (607653/1000000)⟩, ⟨134, false, (174751/200000)⟩, ⟨13, true, (118687/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [49, 62, 11, 73, 54, 51], ⟨56, false, (73469/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [48, 4, 71, 72, 34, 28, 18], ⟨367, true, (5831/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [48, 64, 66, 69, 2, 32, 11], ⟨267, true, (18437/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 7, 30, 70, 88, 17, 87], ⟨26, true, (3184/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [10, 24, 67, 32, 89, 18, 88], ⟨27, true, (12441/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [41, 65, 3, 72, 70, 27, 40], ⟨156, true, (42901/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [42, 66, 4, 73, 46, 67, 40], ⟨569, true, (23739/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [12, 64, 5, 70, 13, 51], ⟨347, false, (324833/500000)⟩⟩]
def state19 : List Endpoint := [⟨347, false, (324833/500000)⟩, ⟨569, true, (23739/200000)⟩, ⟨156, true, (42901/250000)⟩, ⟨27, true, (12441/100000)⟩, ⟨26, true, (3184/15625)⟩, ⟨267, true, (18437/125000)⟩, ⟨367, true, (5831/40000)⟩, ⟨56, false, (73469/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 65, 6, 71, 76, 12], ⟨147, true, (63489/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 66, 7, 72, 49, 67, 2], ⟨579, true, (3009/25000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [51, 66, 69, 70, 35, 10, 85], ⟨236, true, (95953/1000000)⟩⟩, ⟨.polynomial 0, [7, 93, 84], ⟨24, true, (24361/62500)⟩⟩, ⟨.polynomial 35, [93, 92, 14], ⟨45, true, (356029/1000000)⟩⟩, ⟨.polynomial 36, [94, 91, 4], ⟨14, true, (156489/500000)⟩⟩, ⟨.polynomial 37, [94, 90, 15], ⟨56, true, (8257/25000)⟩⟩, ⟨.polynomial 38, [88, 12, 75], ⟨247, true, (41687/125000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (41687/125000)⟩, ⟨56, true, (8257/25000)⟩, ⟨14, true, (156489/500000)⟩, ⟨45, true, (356029/1000000)⟩, ⟨24, true, (24361/62500)⟩, ⟨236, true, (95953/1000000)⟩, ⟨579, true, (3009/25000)⟩, ⟨147, true, (63489/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨247, true, (41687/125000)⟩, ⟨56, true, (8257/25000)⟩, ⟨14, true, (156489/500000)⟩, ⟨45, true, (356029/1000000)⟩, ⟨24, true, (24361/62500)⟩, ⟨236, true, (95953/1000000)⟩, ⟨579, true, (3009/25000)⟩, ⟨347, false, (324833/500000)⟩, ⟨569, true, (23739/200000)⟩, ⟨156, true, (42901/250000)⟩, ⟨27, true, (12441/100000)⟩, ⟨26, true, (3184/15625)⟩, ⟨367, true, (5831/40000)⟩, ⟨56, false, (73469/125000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨136, false, (607653/1000000)⟩, ⟨134, false, (174751/200000)⟩, ⟨123, true, (10811/100000)⟩, ⟨479, true, (90903/500000)⟩, ⟨379, true, (109399/1000000)⟩, ⟨149, true, (146003/1000000)⟩, ⟨358, true, (2501/25000)⟩, ⟨138, true, (56513/500000)⟩, ⟨234, true, (10811/100000)⟩, ⟨368, true, (23781/250000)⟩, ⟨359, true, (9843/40000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨346, false, (141667/500000)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (265333454597/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 19, 21, 22, 24, 31, 32, 37, 39, 40, 41, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [55, 54, 14], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 41, [52, 13, 45], ⟨347, true, (13271/40000)⟩⟩, ⟨.polynomial 42, [49, 14, 43], ⟨136, true, (13271/40000)⟩⟩, ⟨.polynomial 43, [50, 22, 17], ⟨139, true, (162151/500000)⟩⟩, ⟨.polynomial 4, [73, 25, 71, 63, 40], ⟨235, true, (52461/500000)⟩⟩, ⟨.polynomial 44, [54, 29, 53, 27, 20], ⟨358, true, (10037/100000)⟩⟩, ⟨.polynomial 6, [8, 63, 72, 64, 45], ⟨146, true, (135723/1000000)⟩⟩, ⟨.polynomial 53, [60, 27, 59, 52, 37], ⟨145, true, (127397/1000000)⟩⟩]
def state21 : List Endpoint := [⟨145, true, (127397/1000000)⟩, ⟨146, true, (135723/1000000)⟩, ⟨358, true, (10037/100000)⟩, ⟨235, true, (52461/500000)⟩, ⟨139, true, (162151/500000)⟩, ⟨136, true, (13271/40000)⟩, ⟨347, true, (13271/40000)⟩, ⟨129, true, (307903/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [60, 50, 4, 0, 35], ⟨149, true, (146819/1000000)⟩⟩, ⟨.polynomial 47, [61, 50, 56, 2, 24], ⟨147, true, (126987/1000000)⟩⟩, ⟨.polynomial 49, [52, 75, 1, 74, 55, 72, 38], ⟨79, true, (2023/20000)⟩⟩, ⟨.polynomial 17, [53, 62, 2, 59, 56, 8, 39], ⟨369, true, (173719/1000000)⟩⟩, ⟨.polynomial 50, [35, 21, 70, 60, 29, 58, 28], ⟨256, true, (53303/500000)⟩⟩, ⟨.polynomial 21, [36, 27, 65, 67, 30, 31, 45], ⟨379, true, (111097/1000000)⟩⟩, ⟨.polynomial 54, [67, 28, 6, 0, 66, 20, 41], ⟨479, true, (91327/500000)⟩⟩, ⟨.polynomial 25, [80, 77, 5], ⟨14, true, (312987/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (312987/1000000)⟩, ⟨479, true, (91327/500000)⟩, ⟨379, true, (111097/1000000)⟩, ⟨256, true, (53303/500000)⟩, ⟨369, true, (173719/1000000)⟩, ⟨79, true, (2023/20000)⟩, ⟨147, true, (126987/1000000)⟩, ⟨149, true, (146819/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [73, 3, 62], ⟨245, true, (146303/500000)⟩⟩, ⟨.polynomial 55, [18, 55], ⟨256, true, (10751/100000)⟩⟩, ⟨.polynomial 51, [81, 31], ⟨15, true, (7419/62500)⟩⟩, ⟨.polynomial 56, [19, 52], ⟨257, true, (59269/500000)⟩⟩, ⟨.polynomial 52, [1], ⟨13, true, (7419/62500)⟩⟩, ⟨.polynomial 32, [13], ⟨134, false, (872603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [61, 79, 88, 33, 1, 39, 0], ⟨136, false, (606809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [62, 80, 89, 34, 7, 81], ⟨146, true, (33931/250000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (33931/250000)⟩, ⟨136, false, (606809/1000000)⟩, ⟨134, false, (872603/1000000)⟩, ⟨13, true, (7419/62500)⟩, ⟨257, true, (59269/500000)⟩, ⟨15, true, (7419/62500)⟩, ⟨256, true, (10751/100000)⟩, ⟨245, true, (146303/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [62, 4, 88, 34, 85, 23, 66], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [62, 79, 14, 35, 28, 8, 70], ⟨457, true, (10661/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [63, 80, 15, 36, 27, 8, 34], ⟨567, true, (145921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [62, 1, 91, 92, 96, 50, 22], ⟨237, true, (24203/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [61, 74, 10, 85, 66, 63], ⟨56, false, (587691/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [60, 4, 83, 84, 34, 26, 17], ⟨367, true, (146621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 6, 27, 81, 99, 34, 98], ⟨26, true, (102919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [9, 21, 78, 29, 100, 35, 99], ⟨27, true, (124629/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (124629/1000000)⟩, ⟨26, true, (102919/500000)⟩, ⟨367, true, (146621/1000000)⟩, ⟨56, false, (587691/1000000)⟩, ⟨237, true, (24203/250000)⟩, ⟨567, true, (145921/1000000)⟩, ⟨457, true, (10661/62500)⟩, ⟨179, true, (24393/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨27, true, (124629/1000000)⟩, ⟨26, true, (102919/500000)⟩, ⟨367, true, (146621/1000000)⟩, ⟨56, false, (587691/1000000)⟩, ⟨237, true, (24203/250000)⟩, ⟨567, true, (145921/1000000)⟩, ⟨457, true, (10661/62500)⟩, ⟨179, true, (24393/200000)⟩, ⟨146, true, (33931/250000)⟩, ⟨136, false, (606809/1000000)⟩, ⟨134, false, (872603/1000000)⟩, ⟨256, true, (10751/100000)⟩, ⟨479, true, (91327/500000)⟩, ⟨379, true, (111097/1000000)⟩, ⟨149, true, (146819/1000000)⟩, ⟨358, true, (10037/100000)⟩, ⟨579, true, (3009/25000)⟩, ⟨347, false, (324833/500000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨359, true, (9843/40000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨346, false, (141667/500000)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨38, false, (558181/1000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (66477109/125500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 18, 23, 26, 38, 39, 49, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [17, 39, 2, 45, 20, 40, 16], ⟨569, true, (118829/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [10, 37, 3, 43, 11, 25], ⟨347, false, (162139/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 38, 4, 44, 48, 10], ⟨147, true, (31791/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 39, 5, 45, 23, 40, 2], ⟨579, true, (60209/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [25, 39, 42, 43, 23, 8, 57], ⟨236, true, (47977/500000)⟩⟩, ⟨.polynomial 0, [6, 65, 56], ⟨24, true, (195919/500000)⟩⟩, ⟨.polynomial 35, [65, 64, 12], ⟨45, true, (11143/31250)⟩⟩, ⟨.polynomial 36, [66, 63, 4], ⟨14, true, (78291/250000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (78291/250000)⟩, ⟨45, true, (11143/31250)⟩, ⟨24, true, (195919/500000)⟩, ⟨236, true, (47977/500000)⟩, ⟨579, true, (60209/500000)⟩, ⟨147, true, (31791/250000)⟩, ⟨347, false, (162139/250000)⟩, ⟨569, true, (118829/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [66, 62, 13], ⟨56, true, (331921/1000000)⟩⟩, ⟨.polynomial 57, [60, 20, 50], ⟨245, true, (29351/100000)⟩⟩, ⟨.polynomial 40, [59, 58, 17], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 41, [56, 13, 50], ⟨347, true, (332621/1000000)⟩⟩, ⟨.polynomial 42, [54, 14, 48], ⟨136, true, (332621/1000000)⟩⟩, ⟨.polynomial 43, [55, 26, 20], ⟨139, true, (163031/500000)⟩⟩, ⟨.polynomial 4, [77, 29, 75, 67, 45], ⟨235, true, (104977/1000000)⟩⟩, ⟨.polynomial 6, [7, 66, 75, 67, 49], ⟨146, true, (33937/250000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (33937/250000)⟩, ⟨235, true, (104977/1000000)⟩, ⟨139, true, (163031/500000)⟩, ⟨136, true, (332621/1000000)⟩, ⟨347, true, (332621/1000000)⟩, ⟨129, true, (61593/200000)⟩, ⟨245, true, (29351/100000)⟩, ⟨56, true, (331921/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [63, 30, 62, 56, 41], ⟨145, true, (127673/1000000)⟩⟩, ⟨.polynomial 7, [7, 54, 67, 57, 40], ⟨259, true, (48181/250000)⟩⟩, ⟨.polynomial 46, [64, 55, 4, 1, 40], ⟨149, true, (29451/200000)⟩⟩, ⟨.polynomial 47, [65, 55, 61, 3, 28], ⟨147, true, (127167/1000000)⟩⟩, ⟨.polynomial 58, [16, 14, 68, 13, 2, 79, 49], ⟨257, true, (118959/1000000)⟩⟩, ⟨.polynomial 49, [58, 80, 2, 79, 61, 77, 44], ⟨79, true, (101283/1000000)⟩⟩, ⟨.polynomial 17, [59, 67, 3, 65, 62, 9, 45], ⟨369, true, (174109/1000000)⟩⟩, ⟨.polynomial 21, [42, 30, 69, 71, 41, 35, 50], ⟨379, true, (111209/1000000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (111209/1000000)⟩, ⟨369, true, (174109/1000000)⟩, ⟨79, true, (101283/1000000)⟩, ⟨257, true, (118959/1000000)⟩, ⟨147, true, (127167/1000000)⟩, ⟨149, true, (29451/200000)⟩, ⟨259, true, (48181/250000)⟩, ⟨145, true, (127673/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [71, 31, 7, 0, 70, 20, 46], ⟨479, true, (182797/1000000)⟩⟩, ⟨.polynomial 55, [16, 58], ⟨256, true, (27011/250000)⟩⟩, ⟨.polynomial 51, [83, 29], ⟨15, true, (371/3125)⟩⟩, ⟨.polynomial 52, [0], ⟨13, true, (371/3125)⟩⟩, ⟨.polynomial 32, [11], ⟨134, false, (872327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [63, 80, 89, 30, 1, 47, 0], ⟨136, false, (303303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [63, 9, 88, 30, 85, 19, 67], ⟨179, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [63, 79, 9, 31, 24, 21, 71], ⟨457, true, (17087/100000)⟩⟩]
def state28 : List Endpoint := [⟨457, true, (17087/100000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨136, false, (303303/500000)⟩, ⟨134, false, (872327/1000000)⟩, ⟨13, true, (371/3125)⟩, ⟨15, true, (371/3125)⟩, ⟨256, true, (27011/250000)⟩, ⟨479, true, (182797/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [64, 80, 10, 32, 23, 6, 31], ⟨567, true, (18319/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [63, 1, 91, 92, 96, 52, 18], ⟨237, true, (4841/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [62, 75, 8, 85, 67, 64], ⟨56, false, (293833/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [61, 4, 83, 84, 30, 22, 12], ⟨367, true, (146821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 20, 23, 81, 99, 30, 98], ⟨26, true, (206947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [8, 17, 79, 25, 100, 31, 99], ⟨27, true, (124859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [36, 77, 2, 83, 58, 78, 34], ⟨569, true, (118881/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 75, 3, 81, 85, 23], ⟨147, true, (12721/100000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (12721/100000)⟩, ⟨569, true, (118881/1000000)⟩, ⟨27, true, (124859/1000000)⟩, ⟨26, true, (206947/1000000)⟩, ⟨367, true, (146821/1000000)⟩, ⟨56, false, (293833/500000)⟩, ⟨237, true, (4841/50000)⟩, ⟨567, true, (18319/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨147, true, (12721/100000)⟩, ⟨569, true, (118881/1000000)⟩, ⟨27, true, (124859/1000000)⟩, ⟨26, true, (206947/1000000)⟩, ⟨367, true, (146821/1000000)⟩, ⟨56, false, (293833/500000)⟩, ⟨237, true, (4841/50000)⟩, ⟨567, true, (18319/125000)⟩, ⟨457, true, (17087/100000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨136, false, (303303/500000)⟩, ⟨256, true, (27011/250000)⟩, ⟨479, true, (182797/1000000)⟩, ⟨379, true, (111209/1000000)⟩, ⟨149, true, (29451/200000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨359, true, (9843/40000)⟩, ⟨478, false, (595559/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨49, false, (26021617691/31500500000)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨125, true, (21373657540571/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 21, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [10, 31, 4, 37, 17, 32, 1], ⟨579, true, (30109/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [19, 31, 34, 35, 17, 7, 49], ⟨236, true, (23989/250000)⟩⟩, ⟨.polynomial 0, [5, 57, 48], ⟨24, true, (392947/1000000)⟩⟩, ⟨.polynomial 35, [57, 56, 11], ⟨45, true, (35687/100000)⟩⟩, ⟨.polynomial 36, [58, 55, 4], ⟨14, true, (31321/100000)⟩⟩, ⟨.polynomial 37, [58, 54, 12], ⟨56, true, (41569/125000)⟩⟩, ⟨.polynomial 57, [52, 17, 42], ⟨245, true, (73511/250000)⟩⟩, ⟨.polynomial 40, [51, 50, 16], ⟨129, true, (307973/1000000)⟩⟩]
def state30 : List Endpoint := [⟨129, true, (307973/1000000)⟩, ⟨245, true, (73511/250000)⟩, ⟨56, true, (41569/125000)⟩, ⟨14, true, (31321/100000)⟩, ⟨45, true, (35687/100000)⟩, ⟨24, true, (392947/1000000)⟩, ⟨236, true, (23989/250000)⟩, ⟨579, true, (30109/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [45, 12, 39], ⟨136, true, (332821/1000000)⟩⟩, ⟨.polynomial 43, [46, 22, 18], ⟨139, true, (163091/500000)⟩⟩, ⟨.polynomial 6, [5, 56, 65, 57, 39], ⟨146, true, (67877/500000)⟩⟩, ⟨.polynomial 53, [53, 25, 52, 46, 32], ⟨145, true, (6391/50000)⟩⟩, ⟨.polynomial 7, [5, 44, 57, 47, 32], ⟨259, true, (96443/500000)⟩⟩, ⟨.polynomial 46, [54, 45, 3, 1, 32], ⟨149, true, (147343/1000000)⟩⟩, ⟨.polynomial 58, [13, 11, 57, 10, 1, 68, 39], ⟨257, true, (119181/1000000)⟩⟩, ⟨.polynomial 49, [47, 69, 1, 68, 50, 66, 35], ⟨79, true, (10131/100000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (10131/100000)⟩, ⟨257, true, (119181/1000000)⟩, ⟨149, true, (147343/1000000)⟩, ⟨259, true, (96443/500000)⟩, ⟨145, true, (6391/50000)⟩, ⟨146, true, (67877/500000)⟩, ⟨139, true, (163091/500000)⟩, ⟨136, true, (332821/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 17, [48, 56, 2, 54, 51, 7, 36], ⟨369, true, (43549/250000)⟩⟩, ⟨.polynomial 21, [33, 26, 58, 60, 32, 29, 40], ⟨379, true, (27807/250000)⟩⟩, ⟨.polynomial 54, [60, 27, 6, 0, 59, 17, 37], ⟨479, true, (182843/1000000)⟩⟩, ⟨.polynomial 55, [13, 47], ⟨256, true, (433/4000)⟩⟩, ⟨.polynomial 51, [72, 25], ⟨15, true, (118727/1000000)⟩⟩, ⟨.polynomial 52, [0], ⟨13, true, (118727/1000000)⟩⟩, ⟨.polynomial 32, [10], ⟨134, false, (43609/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [52, 69, 78, 26, 1, 38, 0], ⟨136, false, (606497/1000000)⟩⟩]
def state32 : List Endpoint := [⟨136, false, (606497/1000000)⟩, ⟨134, false, (43609/50000)⟩, ⟨13, true, (118727/1000000)⟩, ⟨15, true, (118727/1000000)⟩, ⟨256, true, (433/4000)⟩, ⟨479, true, (182843/1000000)⟩, ⟨379, true, (27807/250000)⟩, ⟨369, true, (43549/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [52, 9, 77, 26, 74, 16, 56], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [52, 68, 9, 27, 19, 5, 26], ⟨567, true, (146797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [50, 62, 6, 72, 54, 52], ⟨56, false, (73457/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [49, 2, 70, 71, 25, 18, 10], ⟨367, true, (146869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [5, 17, 19, 68, 85, 25, 84], ⟨26, true, (103729/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [5, 60, 1, 66, 70, 18], ⟨147, true, (63617/500000)⟩⟩, ⟨.polynomial 0, [1, 85, 76], ⟨24, true, (196729/500000)⟩⟩, ⟨.polynomial 36, [85, 82, 1], ⟨14, true, (156617/500000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (156617/500000)⟩, ⟨24, true, (196729/500000)⟩, ⟨147, true, (63617/500000)⟩, ⟨26, true, (103729/500000)⟩, ⟨367, true, (146869/1000000)⟩, ⟨56, false, (73457/125000)⟩, ⟨567, true, (146797/1000000)⟩, ⟨179, true, (60987/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨14, true, (156617/500000)⟩, ⟨24, true, (196729/500000)⟩, ⟨26, true, (103729/500000)⟩, ⟨367, true, (146869/1000000)⟩, ⟨56, false, (73457/125000)⟩, ⟨567, true, (146797/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨479, true, (182843/1000000)⟩, ⟨379, true, (27807/250000)⟩, ⟨149, true, (147343/1000000)⟩, ⟨236, true, (23989/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨234, true, (10811/100000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨349, false, (10412339939/12600200000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41376342459429/62750000000000)⟩, ⟨45, false, (41376342459429/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 3, 4, 5, 6, 7, 13, 14, 18, 30, 47, 48, 51, 52, 53, 54, 55, 56, 58, 60, 61, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [39, 36, 5], ⟨56, true, (332797/1000000)⟩⟩, ⟨.polynomial 42, [27, 4, 23], ⟨136, true, (332869/1000000)⟩⟩, ⟨.polynomial 43, [28, 10, 8], ⟨139, true, (163101/500000)⟩⟩, ⟨.polynomial 6, [3, 37, 44, 38, 24], ⟨146, true, (135757/1000000)⟩⟩, ⟨.polynomial 53, [35, 13, 34, 28, 19], ⟨145, true, (2557/20000)⟩⟩, ⟨.polynomial 46, [35, 28, 2, 0, 18], ⟨149, true, (921/6250)⟩⟩, ⟨.polynomial 17, [29, 35, 0, 33, 30, 4, 20], ⟨369, true, (21777/125000)⟩⟩, ⟨.polynomial 21, [19, 13, 37, 39, 18, 14, 24], ⟨379, true, (111233/1000000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (111233/1000000)⟩, ⟨369, true, (21777/125000)⟩, ⟨149, true, (921/6250)⟩, ⟨145, true, (2557/20000)⟩, ⟨146, true, (135757/1000000)⟩, ⟨139, true, (163101/500000)⟩, ⟨136, true, (332869/1000000)⟩, ⟨56, true, (332797/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [34, 0, 14], ⟨139, true, (326207/1000000)⟩⟩, ⟨.polynomial 55, [8, 29], ⟨256, true, (108329/1000000)⟩⟩, ⟨.polynomial 51, [48, 14], ⟨15, true, (11873/100000)⟩⟩, ⟨.polynomial 52, [0], ⟨13, true, (11873/100000)⟩⟩, ⟨.polynomial 32, [7], ⟨134, false, (17443/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [34, 47, 54, 15, 1, 24, 0], ⟨136, false, (24259/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [32, 39, 4, 48, 34, 33], ⟨56, false, (587653/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [31, 21, 47, 48, 25, 13, 8], ⟨367, true, (459/3125)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (459/3125)⟩, ⟨56, false, (587653/1000000)⟩, ⟨136, false, (24259/40000)⟩, ⟨134, false, (17443/20000)⟩, ⟨13, true, (11873/100000)⟩, ⟨15, true, (11873/100000)⟩, ⟨256, true, (108329/1000000)⟩, ⟨139, true, (326207/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [3, 12, 14, 45, 59, 17, 58], ⟨26, true, (103837/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [3, 39, 1, 43, 47, 13], ⟨147, true, (127239/1000000)⟩⟩, ⟨.polynomial 36, [58, 55, 0], ⟨14, true, (313239/1000000)⟩⟩, ⟨.polynomial 42, [45, 3, 41], ⟨136, true, (4161/12500)⟩⟩, ⟨.polynomial 6, [1, 54, 61, 55, 41], ⟨146, true, (67879/500000)⟩⟩, ⟨.polynomial 53, [52, 15, 51, 45, 36], ⟨145, true, (25571/200000)⟩⟩, ⟨.polynomial 46, [52, 45, 13, 0, 35], ⟨149, true, (147363/1000000)⟩⟩, ⟨.polynomial 17, [46, 52, 0, 50, 47, 3, 37], ⟨369, true, (8711/50000)⟩⟩]
def state36 : List Endpoint := [⟨369, true, (8711/50000)⟩, ⟨149, true, (147363/1000000)⟩, ⟨145, true, (25571/200000)⟩, ⟨146, true, (67879/500000)⟩, ⟨136, true, (4161/12500)⟩, ⟨14, true, (313239/1000000)⟩, ⟨147, true, (127239/1000000)⟩, ⟨26, true, (103837/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨369, true, (8711/50000)⟩, ⟨145, true, (25571/200000)⟩, ⟨146, true, (67879/500000)⟩, ⟨136, true, (4161/12500)⟩, ⟨26, true, (103837/500000)⟩, ⟨56, false, (587653/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨236, true, (23989/250000)⟩, ⟨123, true, (10811/100000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 2, 3, 4, 7, 9, 30, 34, 35, 38, 40, 45, 46, 47, 50, 51, 52, 54, 56, 57, 58, 62, 64, 65] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [21, 5], ⟨15, true, (118731/1000000)⟩⟩, ⟨.polynomial 52, [0], ⟨13, true, (118731/1000000)⟩⟩, ⟨.polynomial 32, [3], ⟨134, false, (174429/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [14, 23, 26, 7, 1, 11, 0], ⟨136, false, (606471/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [14, 10, 22, 23, 11, 7, 4], ⟨367, true, (73441/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 17, 0, 19, 22, 7], ⟨147, true, (3181/25000)⟩⟩]
def state37 : List Endpoint := [⟨147, true, (3181/25000)⟩, ⟨367, true, (73441/500000)⟩, ⟨136, false, (606471/1000000)⟩, ⟨134, false, (174429/200000)⟩, ⟨13, true, (118731/1000000)⟩, ⟨15, true, (118731/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-67879/500000),[])]
def factor4 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-3181/25000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[2]),(-1,[4])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (67879/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((67879/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (3181/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((3181/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((267153/500000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((313297/500000),(220/251)), ((28167/100000),(740737/1000000)), ((31/251),(241291/500000)), ((6683/25000),(149851/200000)), ((35259/50000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((706031/1000000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((105881/200000),(220/251)), ((133329/250000),(220/251)), ((265889/500000),(220/251)), ((265889/500000),(220/251)), ((38941/62500),(220/251)), ((274631/1000000),(740737/1000000)), ((31/251),(241291/500000)), ((267119/1000000),(149851/200000)), ((35091/50000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((703859/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(35091/50000)⟩, ⟨1,3,true,(133329/250000)⟩, ⟨2,13,true,(703859/1000000)⟩, ⟨3,7,false,(740737/1000000)⟩, ⟨4,9,false,(149851/200000)⟩, ⟨5,9,true,(267119/1000000)⟩, ⟨6,7,true,(274631/1000000)⟩, ⟨7,6,true,(38941/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((265889/500000),(220/251)), ((267153/500000),(220/251)), ((133329/250000),(220/251)), ((133329/250000),(220/251)), ((38941/62500),(220/251)), ((278889/1000000),(740737/1000000)), ((31/251),(241291/500000)), ((133621/500000),(149851/200000)), ((703859/1000000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((35259/50000),1)]
def cutGroup1 : List Cut := [⟨8,5,true,(133329/250000)⟩, ⟨9,2,true,(265889/500000)⟩, ⟨10,4,true,(133329/250000)⟩, ⟨0,10,true,(703859/1000000)⟩, ⟨1,3,true,(267153/500000)⟩, ⟨2,13,true,(35259/50000)⟩, ⟨5,9,true,(133621/500000)⟩, ⟨6,7,true,(278889/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((133329/250000),(220/251)), ((26747/50000),(220/251)), ((267153/500000),(220/251)), ((267153/500000),(220/251)), ((312603/500000),(220/251)), ((278889/1000000),(740737/1000000)), ((31/251),(241291/500000)), ((6683/25000),(149851/200000)), ((35259/50000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((706031/1000000),1)]
def cutGroup2 : List Cut := [⟨7,6,true,(312603/500000)⟩, ⟨8,5,true,(267153/500000)⟩, ⟨9,2,true,(133329/250000)⟩, ⟨10,4,true,(267153/500000)⟩, ⟨0,10,true,(35259/50000)⟩, ⟨1,3,true,(26747/50000)⟩, ⟨2,13,true,(706031/1000000)⟩, ⟨5,9,true,(6683/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨6,7,true,(28167/100000)⟩, ⟨7,6,true,(313297/500000)⟩, ⟨8,5,true,(26747/50000)⟩, ⟨9,2,true,(267153/500000)⟩, ⟨10,4,true,(26747/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  exact coordinate_bounds p hbox hs hstate37


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmmm
