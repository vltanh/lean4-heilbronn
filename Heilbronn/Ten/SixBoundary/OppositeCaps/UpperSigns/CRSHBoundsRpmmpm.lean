module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the CR/SH route BoundsRpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpm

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    have hp : InTriangle (W 7) (W 1) (W 8) (W 9) := ⟨Bracket.read_sound (b := (1,8,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (8,9,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 1) (W 8) (W 9) := by
      intro hq
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,6) false
    exact h
  let tb17 := (Bracket.fact (1,8,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C3

namespace C4
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C3.terms (by simpa [C3.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C4.terms (by
      have h := p.upper_area.1
      norm_num [C4.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [31, 21, 28, 23, 5], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 1, [32, 15, 28, 20, 2], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 2, [17, 3], ⟨146, true, (122023/1000000)⟩⟩, ⟨.polynomial 3, [39], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 4, [27], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [14, 35, 43, 44, 41, 32, 28], ⟨156, true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [15, 36, 44, 45, 40, 4, 25], ⟨167, true, (24473/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [13, 21, 41, 42, 44, 28, 6], ⟨478, true, (9591/100000)⟩⟩]
def state0 : List Endpoint := [⟨478, true, (9591/100000)⟩, ⟨167, true, (24473/250000)⟩, ⟨156, true, (36889/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨148, true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [3, 5, 34, 38, 10, 8], ⟨169, false, (586241/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [12, 22, 33, 35, 41, 32, 30], ⟨456, true, (122181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [13, 23, 34, 36, 39, 29, 2], ⟨467, true, (118461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 25, 30, 33, 52, 51, 7], ⟨37, true, (9453/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [13, 26, 31, 34, 17, 7], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 23, 25, 6, 36, 3, 33], ⟨457, true, (25427/200000)⟩⟩, ⟨.polynomial 5, [44, 39, 3], ⟨347, true, (304461/1000000)⟩⟩, ⟨.polynomial 6, [1, 34, 29], ⟨145, true, (62627/200000)⟩⟩]
def state1 : List Endpoint := [⟨145, true, (62627/200000)⟩, ⟨347, true, (304461/1000000)⟩, ⟨457, true, (25427/200000)⟩, ⟨347, false, (36313/62500)⟩, ⟨37, true, (9453/31250)⟩, ⟨467, true, (118461/1000000)⟩, ⟨456, true, (122181/1000000)⟩, ⟨169, false, (586241/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 7, [57, 41, 4, 46, 3], ⟨36, true, (46539/500000)⟩⟩, ⟨.polynomial 0, [48, 38, 45, 1, 22], ⟨148, true, (11917/100000)⟩⟩, ⟨.polynomial 8, [59, 32, 49, 53, 14, 4, 25], ⟨357, true, (4187/31250)⟩⟩, ⟨.polynomial 9, [2, 57, 49], ⟨34, true, (139539/500000)⟩⟩, ⟨.polynomial 2, [14, 21], ⟨146, true, (129069/1000000)⟩⟩, ⟨.polynomial 4, [5], ⟨134, false, (137373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [31, 52, 60, 5, 58, 49, 6], ⟨156, true, (149449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 49, 53, 25, 23], ⟨169, false, (145271/250000)⟩⟩]
def state2 : List Endpoint := [⟨169, false, (145271/250000)⟩, ⟨156, true, (149449/500000)⟩, ⟨134, false, (137373/200000)⟩, ⟨146, true, (129069/1000000)⟩, ⟨34, true, (139539/500000)⟩, ⟨357, true, (4187/31250)⟩, ⟨148, true, (11917/100000)⟩, ⟨36, true, (46539/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [11, 13, 49, 54, 4, 12], ⟨36, true, (9309/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 39, 23, 6, 53, 46, 7], ⟨478, true, (97/1000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [29, 39, 50, 52, 58, 10, 47], ⟨456, true, (63391/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [30, 40, 51, 53, 12, 46, 1], ⟨467, true, (3051/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 42, 47, 14, 8, 68, 24], ⟨37, true, (75627/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [30, 43, 48, 15, 34, 7], ⟨347, false, (34869/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 40, 42, 23, 14, 3, 50], ⟨457, true, (66819/500000)⟩⟩, ⟨.polynomial 10, [6, 69, 61], ⟨34, true, (27909/100000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (27909/100000)⟩, ⟨457, true, (66819/500000)⟩, ⟨347, false, (34869/62500)⟩, ⟨37, true, (75627/250000)⟩, ⟨467, true, (3051/25000)⟩, ⟨456, true, (63391/500000)⟩, ⟨478, true, (97/1000)⟩, ⟨36, true, (9309/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨34, true, (27909/100000)⟩, ⟨457, true, (66819/500000)⟩, ⟨347, false, (34869/62500)⟩, ⟨37, true, (75627/250000)⟩, ⟨467, true, (3051/25000)⟩, ⟨156, true, (149449/500000)⟩, ⟨167, true, (24473/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 9, 25, 28, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 72, 74] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 5, [33, 30, 4], ⟨347, true, (7701/25000)⟩⟩, ⟨.polynomial 6, [2, 27, 23], ⟨145, true, (159819/500000)⟩⟩, ⟨.polynomial 7, [2, 32, 5, 35, 4], ⟨36, true, (96949/1000000)⟩⟩, ⟨.polynomial 11, [37, 33, 36, 11, 5], ⟨136, true, (9361/100000)⟩⟩, ⟨.polynomial 0, [38, 32, 36, 2, 18], ⟨148, true, (120221/1000000)⟩⟩, ⟨.polynomial 8, [5, 27, 39, 43, 12, 6, 20], ⟨357, true, (34101/250000)⟩⟩, ⟨.polynomial 9, [3, 46, 39], ⟨34, true, (282949/1000000)⟩⟩, ⟨.polynomial 2, [12, 17], ⟨146, true, (5229/40000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (5229/40000)⟩, ⟨34, true, (282949/1000000)⟩, ⟨357, true, (34101/250000)⟩, ⟨148, true, (120221/1000000)⟩, ⟨136, true, (9361/100000)⟩, ⟨36, true, (96949/1000000)⟩, ⟨145, true, (159819/500000)⟩, ⟨347, true, (7701/25000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 4, [6], ⟨134, false, (340181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [26, 42, 49, 6, 48, 40, 7], ⟨156, true, (149903/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 6, 43, 21, 19], ⟨169, false, (28997/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [13, 15, 41, 44, 4, 14], ⟨36, true, (12199/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [25, 34, 20, 6, 44, 40, 7], ⟨478, true, (24309/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [25, 34, 42, 9, 48, 11, 41], ⟨456, true, (63829/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [26, 35, 43, 10, 13, 40, 1], ⟨467, true, (61279/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [25, 37, 41, 16, 8, 56, 22], ⟨37, true, (151567/500000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (151567/500000)⟩, ⟨467, true, (61279/500000)⟩, ⟨456, true, (63829/500000)⟩, ⟨478, true, (24309/250000)⟩, ⟨36, true, (12199/125000)⟩, ⟨169, false, (28997/50000)⟩, ⟨156, true, (149903/500000)⟩, ⟨134, false, (340181/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 38, 42, 17, 30, 7], ⟨347, false, (553503/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 35, 37, 23, 15, 3, 44], ⟨457, true, (134901/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 36, 38, 24, 13, 42, 41], ⟨478, true, (19473/200000)⟩⟩, ⟨.polynomial 10, [7, 59, 52], ⟨34, true, (35449/125000)⟩⟩, ⟨.polynomial 5, [53, 50, 5], ⟨347, true, (154279/500000)⟩⟩, ⟨.polynomial 6, [3, 47, 43], ⟨145, true, (320901/1000000)⟩⟩, ⟨.polynomial 7, [2, 52, 6, 55, 5], ⟨36, true, (49291/500000)⟩⟩, ⟨.polynomial 11, [57, 53, 56, 31, 6], ⟨136, true, (18871/200000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (18871/200000)⟩, ⟨36, true, (49291/500000)⟩, ⟨145, true, (320901/1000000)⟩, ⟨347, true, (154279/500000)⟩, ⟨34, true, (35449/125000)⟩, ⟨478, true, (19473/200000)⟩, ⟨457, true, (134901/1000000)⟩, ⟨347, false, (553503/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [58, 52, 56, 2, 38], ⟨148, true, (4817/40000)⟩⟩, ⟨.polynomial 9, [2, 65, 58], ⟨34, true, (142291/500000)⟩⟩, ⟨.polynomial 2, [16, 36], ⟨146, true, (65561/500000)⟩⟩, ⟨.polynomial 4, [5], ⟨134, false, (679099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [45, 61, 68, 5, 67, 59, 6], ⟨156, true, (150017/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 5, 62, 40, 38], ⟨169, false, (57961/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [13, 15, 60, 63, 4, 14], ⟨36, true, (24687/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [43, 52, 60, 7, 66, 9, 59], ⟨456, true, (31957/250000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (31957/250000)⟩, ⟨36, true, (24687/250000)⟩, ⟨169, false, (57961/100000)⟩, ⟨156, true, (150017/500000)⟩, ⟨134, false, (679099/1000000)⟩, ⟨146, true, (65561/500000)⟩, ⟨34, true, (142291/500000)⟩, ⟨148, true, (4817/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [44, 53, 61, 8, 11, 58, 13], ⟨467, true, (2453/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 55, 59, 15, 7, 74, 40], ⟨37, true, (303397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 56, 60, 16, 48, 6], ⟨347, false, (69081/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 53, 55, 41, 13, 3, 62], ⟨457, true, (27031/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 54, 56, 42, 11, 60, 59], ⟨478, true, (487/5000)⟩⟩, ⟨.polynomial 10, [6, 77, 70], ⟨34, true, (71187/250000)⟩⟩, ⟨.polynomial 5, [71, 68, 5], ⟨347, true, (6173/20000)⟩⟩, ⟨.polynomial 6, [3, 65, 61], ⟨145, true, (64231/200000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (64231/200000)⟩, ⟨347, true, (6173/20000)⟩, ⟨34, true, (71187/250000)⟩, ⟨478, true, (487/5000)⟩, ⟨457, true, (27031/200000)⟩, ⟨347, false, (69081/125000)⟩, ⟨37, true, (303397/1000000)⟩, ⟨467, true, (2453/20000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨145, true, (64231/200000)⟩, ⟨347, true, (6173/20000)⟩, ⟨34, true, (71187/250000)⟩, ⟨478, true, (487/5000)⟩, ⟨457, true, (27031/200000)⟩, ⟨347, false, (69081/125000)⟩, ⟨37, true, (303397/1000000)⟩, ⟨467, true, (2453/20000)⟩, ⟨156, true, (150017/500000)⟩, ⟨167, true, (24473/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 11, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [2, 32, 6, 35, 5], ⟨36, true, (98973/1000000)⟩⟩, ⟨.polynomial 11, [37, 33, 36, 12, 6], ⟨136, true, (94501/1000000)⟩⟩, ⟨.polynomial 0, [38, 32, 36, 2, 19], ⟨148, true, (60233/500000)⟩⟩, ⟨.polynomial 9, [2, 45, 38], ⟨34, true, (284973/1000000)⟩⟩, ⟨.polynomial 2, [12, 17], ⟨146, true, (65611/500000)⟩⟩, ⟨.polynomial 4, [5], ⟨134, false, (135769/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [25, 41, 48, 5, 47, 39, 6], ⟨156, true, (300083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 5, 42, 21, 19], ⟨169, false, (72443/125000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (72443/125000)⟩, ⟨156, true, (300083/1000000)⟩, ⟨134, false, (135769/200000)⟩, ⟨146, true, (65611/500000)⟩, ⟨34, true, (284973/1000000)⟩, ⟨148, true, (60233/500000)⟩, ⟨136, true, (94501/1000000)⟩, ⟨36, true, (98973/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [13, 15, 40, 43, 4, 14], ⟨36, true, (99011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [24, 32, 40, 7, 46, 9, 39], ⟨456, true, (127863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [25, 33, 41, 8, 11, 38, 13], ⟨467, true, (30667/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 35, 39, 15, 7, 54, 21], ⟨37, true, (303461/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 36, 40, 16, 29, 6], ⟨347, false, (138119/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 33, 35, 22, 13, 3, 42], ⟨457, true, (67603/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 34, 36, 23, 11, 40, 39], ⟨478, true, (97407/1000000)⟩⟩, ⟨.polynomial 10, [6, 57, 50], ⟨34, true, (285011/1000000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (285011/1000000)⟩, ⟨478, true, (97407/1000000)⟩, ⟨457, true, (67603/500000)⟩, ⟨347, false, (138119/250000)⟩, ⟨37, true, (303461/1000000)⟩, ⟨467, true, (30667/250000)⟩, ⟨456, true, (127863/1000000)⟩, ⟨36, true, (99011/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [51, 48, 5], ⟨347, true, (77167/250000)⟩⟩, ⟨.polynomial 6, [3, 45, 41], ⟨145, true, (160603/500000)⟩⟩, ⟨.polynomial 7, [2, 50, 6, 53, 5], ⟨36, true, (99059/1000000)⟩⟩, ⟨.polynomial 11, [55, 51, 54, 30, 6], ⟨136, true, (9453/100000)⟩⟩, ⟨.polynomial 9, [1, 62, 55], ⟨34, true, (285059/1000000)⟩⟩, ⟨.polynomial 2, [14, 34], ⟨146, true, (131243/1000000)⟩⟩, ⟨.polynomial 4, [4], ⟨134, false, (339397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 58, 65, 4, 64, 56, 5], ⟨156, true, (300093/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (300093/1000000)⟩, ⟨134, false, (339397/500000)⟩, ⟨146, true, (131243/1000000)⟩, ⟨34, true, (285059/1000000)⟩, ⟨136, true, (9453/100000)⟩, ⟨36, true, (99059/1000000)⟩, ⟨145, true, (160603/500000)⟩, ⟨347, true, (77167/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 4, 59, 38, 36], ⟨169, false, (579531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [12, 14, 57, 60, 4, 13], ⟨36, true, (99067/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [41, 49, 57, 6, 63, 8, 56], ⟨456, true, (127869/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [42, 50, 58, 7, 10, 55, 12], ⟨467, true, (7667/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 52, 56, 14, 7, 71, 38], ⟨37, true, (12139/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 53, 57, 15, 46, 6], ⟨347, false, (552441/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 50, 52, 39, 12, 3, 59], ⟨457, true, (8451/62500)⟩⟩, ⟨.polynomial 10, [5, 73, 66], ⟨34, true, (285067/1000000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (285067/1000000)⟩, ⟨457, true, (8451/62500)⟩, ⟨347, false, (552441/1000000)⟩, ⟨37, true, (12139/40000)⟩, ⟨467, true, (7667/62500)⟩, ⟨456, true, (127869/1000000)⟩, ⟨36, true, (99067/1000000)⟩, ⟨169, false, (579531/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨34, true, (285067/1000000)⟩, ⟨457, true, (8451/62500)⟩, ⟨347, false, (552441/1000000)⟩, ⟨37, true, (12139/40000)⟩, ⟨467, true, (7667/62500)⟩, ⟨156, true, (300093/1000000)⟩, ⟨167, true, (24473/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [1, 24, 21], ⟨145, true, (5019/15625)⟩⟩, ⟨.polynomial 7, [1, 29, 4, 32, 3], ⟨36, true, (99077/1000000)⟩⟩, ⟨.polynomial 11, [34, 30, 33, 10, 4], ⟨136, true, (11817/125000)⟩⟩, ⟨.polynomial 9, [1, 41, 34], ⟨34, true, (285077/1000000)⟩⟩, ⟨.polynomial 2, [9, 14], ⟨146, true, (8203/62500)⟩⟩, ⟨.polynomial 4, [4], ⟨134, false, (10606/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [22, 37, 44, 4, 43, 35, 5], ⟨156, true, (4689/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 4, 38, 18, 16], ⟨169, false, (72441/125000)⟩⟩]
def state13 : List Endpoint := [⟨169, false, (72441/125000)⟩, ⟨156, true, (4689/15625)⟩, ⟨134, false, (10606/15625)⟩, ⟨146, true, (8203/62500)⟩, ⟨34, true, (285077/1000000)⟩, ⟨136, true, (11817/125000)⟩, ⟨36, true, (99077/1000000)⟩, ⟨145, true, (5019/15625)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [10, 12, 36, 39, 4, 11], ⟨36, true, (99079/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [21, 29, 36, 6, 42, 8, 35], ⟨456, true, (127871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 31, 34, 11, 6, 49, 17], ⟨37, true, (303477/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 32, 35, 12, 25, 5], ⟨347, false, (110487/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 29, 31, 18, 11, 2, 37], ⟨457, true, (67609/500000)⟩⟩, ⟨.polynomial 10, [4, 51, 44], ⟨34, true, (285079/1000000)⟩⟩, ⟨.polynomial 6, [1, 38, 35], ⟨145, true, (160609/500000)⟩⟩, ⟨.polynomial 7, [1, 43, 4, 46, 3], ⟨36, true, (2477/25000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (2477/25000)⟩, ⟨145, true, (160609/500000)⟩, ⟨34, true, (285079/1000000)⟩, ⟨457, true, (67609/500000)⟩, ⟨347, false, (110487/200000)⟩, ⟨37, true, (303477/1000000)⟩, ⟨456, true, (127871/1000000)⟩, ⟨36, true, (99079/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [23, 1, 53, 48, 29], ⟨14, true, (118673/500000)⟩⟩, ⟨.polynomial 9, [1, 55, 48], ⟨34, true, (7127/25000)⟩⟩, ⟨.polynomial 2, [11, 28], ⟨146, true, (131249/1000000)⟩⟩, ⟨.polynomial 4, [4], ⟨134, false, (339391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [8, 24, 48, 51, 27, 3, 55], ⟨16, true, (79301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 42, 45, 8, 3, 60, 28], ⟨37, true, (151739/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 39, 41, 28, 7, 12, 47], ⟨457, true, (135219/1000000)⟩⟩, ⟨.polynomial 6, [0, 47, 44], ⟨145, true, (321219/1000000)⟩⟩]
def state15 : List Endpoint := [⟨145, true, (321219/1000000)⟩, ⟨457, true, (135219/1000000)⟩, ⟨37, true, (151739/500000)⟩, ⟨16, true, (79301/500000)⟩, ⟨134, false, (339391/500000)⟩, ⟨146, true, (131249/1000000)⟩, ⟨34, true, (7127/25000)⟩, ⟨14, true, (118673/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨145, true, (321219/1000000)⟩, ⟨457, true, (135219/1000000)⟩, ⟨37, true, (151739/500000)⟩, ⟨16, true, (79301/500000)⟩, ⟨134, false, (339391/500000)⟩, ⟨146, true, (131249/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨38, false, (31657/55000)⟩, ⟨189, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 31, 34, 39, 42, 44, 45, 46, 47, 48, 51, 52, 53, 54, 57, 58, 60, 62, 64] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [19, 10, 0, 15, 17, 12, 4], ⟨568, true, (119081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [8, 12, 15, 2, 13, 0, 11], ⟨678, true, (48607/500000)⟩⟩, ⟨.polynomial 14, [18, 17, 0], ⟨378, true, (141607/500000)⟩⟩, ⟨.polynomial 15, [26, 0, 5, 23, 11], ⟨237, true, (18959/200000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (18959/200000)⟩, ⟨378, true, (141607/500000)⟩, ⟨678, true, (48607/500000)⟩, ⟨568, true, (119081/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-79301/500000),[])]
def factor5 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-18959/200000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-131249/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation11
def factor11 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation12
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation12
def factor12 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (79301/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((79301/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (18959/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((18959/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (131249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((131249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation12.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation12.rel.index facts true).getD [] = (CoordinateRelation12.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.rel.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((21063/100000),(220/251)), ((31/251),(720113/1000000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((710803/1000000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((21063/100000),(220/251)), ((31/251),(372623/500000)), ((31/251),(220/251)), ((125891/1000000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((710803/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,13,true,(537603/1000000)⟩, ⟨3,13,true,(710803/1000000)⟩, ⟨4,6,true,(21063/100000)⟩, ⟨5,9,true,(125891/1000000)⟩, ⟨6,7,false,(372623/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((21063/100000),(220/251)), ((31/251),(720113/1000000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((25207/40000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((710803/1000000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(519567/1000000)⟩, ⟨8,8,false,(161721/250000)⟩, ⟨9,7,false,(744181/1000000)⟩, ⟨10,7,false,(720113/1000000)⟩, ⟨11,0,false,(470329/1000000)⟩, ⟨11,4,true,(529671/1000000)⟩, ⟨12,10,true,(25207/40000)⟩, ⟨7,9,true,(261781/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨13,2,true,(529671/1000000)⟩, ⟨12,10,true,(321639/500000)⟩, ⟨1,10,true,(702049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  exact coordinate_bounds p hs hstate16


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (6,9,0) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21657389062093/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((337856085817/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-253979/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2286478092909/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,7,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht5 (by rfl)
  let tb16 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    have hp : InTriangle (W 7) (W 1) (W 8) (W 9) := ⟨Bracket.read_sound (b := (1,8,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (8,9,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 1) (W 8) (W 9) := by
      intro hq
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,6) false
    exact h
  let tb17 := (Bracket.fact (1,8,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (343758939713/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((343758939713/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (143931611/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((143931611/251000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (107068389/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-107068389/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.supportPent (1,6,8,4,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C4

namespace C5
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C5

namespace C6
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C4.terms (by simpa [C4.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C5.terms (by
      have h := p.upper_area.1
      norm_num [C5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 15, 22, 17, 5], ⟨148, true, (69757/500000)⟩⟩, ⟨.polynomial 1, [33, 13, 29, 22, 7], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 2, [27, 14, 23, 15, 3], ⟨137, true, (155083/1000000)⟩⟩, ⟨.polynomial 3, [13, 3], ⟨146, true, (124037/1000000)⟩⟩, ⟨.polynomial 4, [33], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 5, [22], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [13, 30, 36, 37, 35, 27, 23], ⟨156, true, (307211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [14, 31, 37, 38, 34, 4, 20], ⟨167, true, (99987/1000000)⟩⟩]
def state0 : List Endpoint := [⟨167, true, (99987/1000000)⟩, ⟨156, true, (307211/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨146, true, (124037/1000000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (69757/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [2, 4, 28, 32, 10, 8], ⟨169, false, (73161/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 21, 6, 7, 31, 24, 8], ⟨478, true, (100921/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [13, 21, 28, 30, 36, 27, 25], ⟨456, true, (122181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [14, 22, 29, 31, 34, 24, 1], ⟨467, true, (119137/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 24, 25, 28, 45, 44, 7], ⟨37, true, (64057/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [14, 25, 26, 29, 18, 7], ⟨347, false, (281707/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 22, 23, 6, 31, 3, 28], ⟨457, true, (127191/1000000)⟩⟩, ⟨.polynomial 6, [39, 34, 3], ⟨347, true, (305137/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (305137/1000000)⟩, ⟨457, true, (127191/1000000)⟩, ⟨347, false, (281707/500000)⟩, ⟨37, true, (64057/200000)⟩, ⟨467, true, (119137/1000000)⟩, ⟨456, true, (122181/1000000)⟩, ⟨478, true, (100921/1000000)⟩, ⟨169, false, (73161/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 7, [1, 29, 28], ⟨145, true, (313191/1000000)⟩⟩, ⟨.polynomial 8, [50, 36, 4, 41, 3], ⟨36, true, (99563/1000000)⟩⟩, ⟨.polynomial 9, [43, 37, 42, 15, 4], ⟨136, true, (9601/100000)⟩⟩, ⟨.polynomial 0, [44, 34, 41, 2, 24], ⟨148, true, (5851/40000)⟩⟩, ⟨.polynomial 10, [2, 50, 44], ⟨34, true, (285563/1000000)⟩⟩, ⟨.polynomial 11, [14, 22], ⟨146, true, (67503/500000)⟩⟩, ⟨.polynomial 5, [5], ⟨134, false, (686809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [30, 47, 53, 5, 52, 44, 6], ⟨156, true, (311331/1000000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (311331/1000000)⟩, ⟨134, false, (686809/1000000)⟩, ⟨146, true, (67503/500000)⟩, ⟨34, true, (285563/1000000)⟩, ⟨148, true, (5851/40000)⟩, ⟨136, true, (9601/100000)⟩, ⟨36, true, (99563/1000000)⟩, ⟨145, true, (313191/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 5, 48, 26, 24], ⟨169, false, (579541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [11, 13, 44, 49, 4, 12], ⟨36, true, (25001/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [30, 38, 23, 24, 48, 41, 6], ⟨478, true, (102073/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [30, 38, 45, 8, 53, 10, 42], ⟨456, true, (126789/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [31, 39, 46, 9, 12, 41, 1], ⟨467, true, (61427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 41, 42, 14, 8, 61, 24], ⟨37, true, (160359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 42, 43, 15, 35, 7], ⟨347, false, (540313/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 39, 40, 23, 14, 3, 45], ⟨457, true, (33439/250000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (33439/250000)⟩, ⟨347, false, (540313/1000000)⟩, ⟨37, true, (160359/500000)⟩, ⟨467, true, (61427/500000)⟩, ⟨456, true, (126789/1000000)⟩, ⟨478, true, (102073/1000000)⟩, ⟨36, true, (25001/250000)⟩, ⟨169, false, (579541/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 12, [6, 62, 56], ⟨34, true, (71501/250000)⟩⟩, ⟨.polynomial 6, [57, 52, 4], ⟨347, true, (154427/500000)⟩⟩, ⟨.polynomial 7, [2, 47, 46], ⟨145, true, (79939/250000)⟩⟩, ⟨.polynomial 8, [2, 54, 5, 59, 4], ⟨36, true, (10443/100000)⟩⟩, ⟨.polynomial 9, [61, 55, 60, 33, 5], ⟨136, true, (20023/200000)⟩⟩, ⟨.polynomial 0, [62, 52, 59, 2, 42], ⟨148, true, (147573/1000000)⟩⟩, ⟨.polynomial 10, [2, 68, 62], ⟨34, true, (29043/100000)⟩⟩, ⟨.polynomial 11, [15, 40], ⟨146, true, (136817/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (136817/1000000)⟩, ⟨34, true, (29043/100000)⟩, ⟨148, true, (147573/1000000)⟩, ⟨136, true, (20023/200000)⟩, ⟨36, true, (10443/100000)⟩, ⟨145, true, (79939/250000)⟩, ⟨347, true, (154427/500000)⟩, ⟨34, true, (71501/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (136817/1000000)⟩, ⟨34, true, (29043/100000)⟩, ⟨148, true, (147573/1000000)⟩, ⟨136, true, (20023/200000)⟩, ⟨36, true, (10443/100000)⟩, ⟨145, true, (79939/250000)⟩, ⟨347, true, (154427/500000)⟩, ⟨457, true, (33439/250000)⟩, ⟨347, false, (540313/1000000)⟩, ⟨37, true, (160359/500000)⟩, ⟨467, true, (61427/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 32, 35, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 54, 55, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 72] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 5, [5], ⟨134, false, (170061/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [22, 34, 39, 5, 38, 32, 6], ⟨156, true, (156181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 5, 35, 19, 17], ⟨169, false, (28887/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [11, 13, 33, 36, 4, 12], ⟨36, true, (13149/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 29, 17, 18, 36, 32, 6], ⟨478, true, (51147/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [23, 29, 34, 8, 40, 10, 33], ⟨456, true, (63837/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [24, 30, 35, 9, 12, 32, 1], ⟨467, true, (123441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 32, 33, 14, 8, 46, 19], ⟨37, true, (321507/1000000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (321507/1000000)⟩, ⟨467, true, (123441/1000000)⟩, ⟨456, true, (63837/500000)⟩, ⟨478, true, (51147/500000)⟩, ⟨36, true, (13149/125000)⟩, ⟨169, false, (28887/50000)⟩, ⟨156, true, (156181/500000)⟩, ⟨134, false, (170061/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 33, 34, 15, 28, 7], ⟨347, false, (535877/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 31, 32, 20, 14, 3, 36], ⟨457, true, (67541/500000)⟩⟩, ⟨.polynomial 12, [6, 48, 43], ⟨34, true, (36399/125000)⟩⟩, ⟨.polynomial 6, [44, 41, 4], ⟨347, true, (309441/1000000)⟩⟩, ⟨.polynomial 7, [2, 38, 37], ⟨145, true, (160541/500000)⟩⟩, ⟨.polynomial 8, [2, 43, 5, 46, 4], ⟨36, true, (26583/250000)⟩⟩, ⟨.polynomial 9, [48, 44, 47, 27, 5], ⟨136, true, (100943/1000000)⟩⟩, ⟨.polynomial 0, [49, 43, 47, 2, 35], ⟨148, true, (29567/200000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (29567/200000)⟩, ⟨136, true, (100943/1000000)⟩, ⟨36, true, (26583/250000)⟩, ⟨145, true, (160541/500000)⟩, ⟨347, true, (309441/1000000)⟩, ⟨34, true, (36399/125000)⟩, ⟨457, true, (67541/500000)⟩, ⟨347, false, (535877/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [2, 54, 49], ⟨34, true, (73083/250000)⟩⟩, ⟨.polynomial 11, [15, 33], ⟨146, true, (13727/100000)⟩⟩, ⟨.polynomial 5, [5], ⟨134, false, (339459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 52, 57, 5, 56, 50, 6], ⟨156, true, (312627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 5, 53, 37, 35], ⟨169, false, (144343/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [12, 14, 51, 54, 4, 13], ⟨36, true, (10653/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 47, 35, 36, 54, 50, 6], ⟨478, true, (51169/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [41, 47, 52, 8, 58, 10, 51], ⟨456, true, (127853/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (127853/1000000)⟩, ⟨478, true, (51169/500000)⟩, ⟨36, true, (10653/100000)⟩, ⟨169, false, (144343/250000)⟩, ⟨156, true, (312627/1000000)⟩, ⟨134, false, (339459/500000)⟩, ⟨146, true, (13727/100000)⟩, ⟨34, true, (73083/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [42, 48, 53, 9, 12, 50, 1], ⟨467, true, (61769/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 50, 51, 15, 8, 64, 37], ⟨37, true, (40227/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [42, 51, 52, 16, 46, 7], ⟨347, false, (267491/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 49, 50, 38, 14, 3, 54], ⟨457, true, (16919/125000)⟩⟩, ⟨.polynomial 12, [6, 66, 61], ⟨34, true, (29253/100000)⟩⟩, ⟨.polynomial 6, [62, 59, 4], ⟨347, true, (154769/500000)⟩⟩, ⟨.polynomial 7, [2, 56, 55], ⟨145, true, (40169/125000)⟩⟩, ⟨.polynomial 8, [2, 61, 5, 64, 4], ⟨36, true, (26699/250000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (26699/250000)⟩, ⟨145, true, (40169/125000)⟩, ⟨347, true, (154769/500000)⟩, ⟨34, true, (29253/100000)⟩, ⟨457, true, (16919/125000)⟩, ⟨347, false, (267491/500000)⟩, ⟨37, true, (40227/125000)⟩, ⟨467, true, (61769/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (26699/250000)⟩, ⟨145, true, (40169/125000)⟩, ⟨347, true, (154769/500000)⟩, ⟨457, true, (16919/125000)⟩, ⟨347, false, (267491/500000)⟩, ⟨37, true, (40227/125000)⟩, ⟨467, true, (61769/500000)⟩, ⟨156, true, (312627/1000000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨137, true, (155083/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 12, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [31, 27, 30, 10, 4], ⟨136, true, (12639/125000)⟩⟩, ⟨.polynomial 0, [32, 26, 30, 2, 18], ⟨148, true, (147889/1000000)⟩⟩, ⟨.polynomial 10, [2, 37, 32], ⟨34, true, (73199/250000)⟩⟩, ⟨.polynomial 11, [10, 16], ⟨146, true, (68693/500000)⟩⟩, ⟨.polynomial 5, [5], ⟨134, false, (84831/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [23, 35, 40, 5, 39, 33, 6], ⟨156, true, (62537/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 5, 36, 20, 18], ⟨169, false, (577297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [11, 13, 34, 37, 4, 12], ⟨36, true, (53421/500000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (53421/500000)⟩, ⟨169, false, (577297/1000000)⟩, ⟨156, true, (62537/200000)⟩, ⟨134, false, (84831/125000)⟩, ⟨146, true, (68693/500000)⟩, ⟨34, true, (73199/250000)⟩, ⟨148, true, (147889/1000000)⟩, ⟨136, true, (12639/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [24, 30, 18, 19, 37, 33, 6], ⟨478, true, (102347/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [24, 30, 35, 8, 41, 10, 34], ⟨456, true, (127889/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [25, 31, 36, 9, 12, 33, 1], ⟨467, true, (24711/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 33, 34, 14, 8, 47, 20], ⟨37, true, (321891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 34, 35, 15, 29, 7], ⟨347, false, (534799/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 32, 33, 21, 14, 3, 37], ⟨457, true, (67703/500000)⟩⟩, ⟨.polynomial 12, [6, 49, 44], ⟨34, true, (146421/500000)⟩⟩, ⟨.polynomial 6, [45, 42, 4], ⟨347, true, (61911/200000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (61911/200000)⟩, ⟨34, true, (146421/500000)⟩, ⟨457, true, (67703/500000)⟩, ⟨347, false, (534799/1000000)⟩, ⟨37, true, (321891/1000000)⟩, ⟨467, true, (24711/200000)⟩, ⟨456, true, (127889/1000000)⟩, ⟨478, true, (102347/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [2, 39, 38], ⟨145, true, (160703/500000)⟩⟩, ⟨.polynomial 8, [2, 44, 5, 47, 4], ⟨36, true, (1069/10000)⟩⟩, ⟨.polynomial 9, [49, 45, 48, 28, 5], ⟨136, true, (101147/1000000)⟩⟩, ⟨.polynomial 0, [50, 44, 48, 2, 36], ⟨148, true, (147899/1000000)⟩⟩, ⟨.polynomial 11, [14, 33], ⟨146, true, (34353/250000)⟩⟩, ⟨.polynomial 5, [4], ⟨134, false, (339297/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 52, 57, 4, 56, 50, 5], ⟨156, true, (312697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [1, 2, 4, 53, 37, 35], ⟨169, false, (288641/500000)⟩⟩]
def state11 : List Endpoint := [⟨169, false, (288641/500000)⟩, ⟨156, true, (312697/1000000)⟩, ⟨134, false, (339297/500000)⟩, ⟨146, true, (34353/250000)⟩, ⟨148, true, (147899/1000000)⟩, ⟨136, true, (101147/1000000)⟩, ⟨36, true, (1069/10000)⟩, ⟨145, true, (160703/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 46, 34, 35, 53, 49, 4], ⟨478, true, (102349/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [40, 46, 51, 6, 57, 8, 50], ⟨456, true, (15987/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [41, 47, 52, 7, 10, 49, 1], ⟨467, true, (61779/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [40, 49, 50, 13, 44, 5], ⟨347, false, (534763/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 47, 48, 36, 11, 2, 52], ⟨457, true, (135417/1000000)⟩⟩, ⟨.polynomial 7, [0, 52, 51], ⟨145, true, (321417/1000000)⟩⟩, ⟨.polynomial 9, [61, 57, 60, 40, 2], ⟨136, true, (50577/500000)⟩⟩, ⟨.polynomial 11, [8, 44], ⟨146, true, (137417/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (137417/1000000)⟩, ⟨136, true, (50577/500000)⟩, ⟨145, true, (321417/1000000)⟩, ⟨457, true, (135417/1000000)⟩, ⟨347, false, (534763/1000000)⟩, ⟨467, true, (61779/500000)⟩, ⟨456, true, (15987/125000)⟩, ⟨478, true, (102349/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨146, true, (137417/1000000)⟩, ⟨136, true, (50577/500000)⟩, ⟨145, true, (321417/1000000)⟩, ⟨467, true, (61779/500000)⟩, ⟨167, true, (99987/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (343758939713/605000000000)⟩, ⟨145, false, (143931611/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107068389/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨17, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 5, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [2], ⟨134, false, (678583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [0, 1, 2, 22, 9, 7], ⟨169, false, (577279/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [11, 16, 21, 3, 25, 4, 20], ⟨456, true, (63949/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [1, 15, 16, 7, 5, 0, 20], ⟨457, true, (6771/50000)⟩⟩, ⟨.polynomial 7, [0, 20, 19], ⟨145, true, (16071/50000)⟩⟩, ⟨.polynomial 13, [10, 0, 30, 27, 15], ⟨14, true, (119047/500000)⟩⟩, ⟨.polynomial 5, [1], ⟨134, false, (33929/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [14, 22, 23, 3, 18, 0], ⟨347, false, (534753/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, false, (534753/1000000)⟩, ⟨134, false, (33929/50000)⟩, ⟨14, true, (119047/500000)⟩, ⟨145, true, (16071/50000)⟩, ⟨457, true, (6771/50000)⟩, ⟨456, true, (63949/500000)⟩, ⟨169, false, (577279/1000000)⟩, ⟨134, false, (678583/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 11, 28, 29, 13, 2, 32], ⟨16, true, (16121/100000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (16121/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-16121/100000),[])]
def factor1 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state14, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨16, true, (16121/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((16121/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((214093/1000000),(220/251)), ((31/251),(719071/1000000)), ((31/251),(161721/250000)), ((261781/500000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((710803/1000000),1)]

def cutGroup0 : List Cut := [⟨0,6,true,(214093/1000000)⟩, ⟨1,7,false,(719071/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state14, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP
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
  exact coordinate_bounds p hbox hs hstate14


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpm
