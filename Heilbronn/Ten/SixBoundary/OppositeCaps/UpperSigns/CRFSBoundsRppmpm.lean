module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the CR/FS route BoundsRppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmpm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    have h : 0 < sarea (W 0) (W 7) (W 9) := by
      by_contra! hn
      have htrial : 0 ≤ sarea (W 7) (W 0) (W 9) := by
        rw [sarea_swap₁₂]
        exact neg_nonneg.mpr hn
      have hp : 0 < sarea (W 7) (W 0) (W 7) := (hc.both_side_pos hP hQ (F := W 7) (G := W 0) (vertexTest_sound (i := 7) (j := 0) (k := 3) ht15 (by decide)) (vertexTest_sound (i := 7) (j := 0) (k := 8) ht15 (by decide)) (vertexTest_sound (i := 7) (j := 0) (k := 5) ht15 (by decide)) (htrial) (Or.inl (Or.inl (Bracket.read_sound (b := (7,0,3)) (sg := true) ht15 (by decide))))).2
      rw [sarea_self₁₃] at hp
      exact (lt_irrefl _ hp).elim
    apply Bracket.fact_intro (0,7,9) true
    exact h
  let tb16 := (Bracket.fact (0,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (-1,[369, 479]), (1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,0,4,1,7⟩
def clause : Clause := [[(-1,[34, 137]), (-1,[13, 347]), (1,[37, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [[(1,[34]), (1,[14]), (-1,[13]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 36, 32], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 37, 30], ⟨469, false, (65333/100000)⟩⟩, ⟨.polynomial 2, [7, 30, 21], ⟨347, false, (65333/100000)⟩⟩, ⟨.polynomial 3, [44, 37, 43, 40, 4], ⟨234, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [40, 32, 37, 35, 1], ⟨369, true, (112027/1000000)⟩⟩, ⟨.polynomial 5, [40, 26, 38, 27, 11], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [61, 43, 55, 47, 13], ⟨13, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [0, 28, 49, 44, 17], ⟨139, true, (19693/200000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (19693/200000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨369, true, (112027/1000000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨347, false, (65333/100000)⟩, ⟨469, false, (65333/100000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 25, 0, 31, 10], ⟨149, true, (783/8000)⟩⟩, ⟨.polynomial 9, [42, 21, 4, 3, 7], ⟨379, true, (116491/1000000)⟩⟩, ⟨.polynomial 10, [6, 53, 47, 64, 51, 57, 17], ⟨37, true, (94759/1000000)⟩⟩, ⟨.polynomial 11, [64, 50, 44, 66, 57, 52, 18], ⟨39, true, (66421/500000)⟩⟩, ⟨.polynomial 12, [62, 2, 37, 0, 56, 45, 14], ⟨47, true, (63489/500000)⟩⟩, ⟨.polynomial 13, [65, 35, 57, 50, 2, 40, 23], ⟨357, true, (38419/250000)⟩⟩, ⟨.polynomial 14, [45, 5, 26, 51, 9, 36, 13], ⟨379, true, (60871/500000)⟩⟩, ⟨.polynomial 15, [52, 27, 6, 46, 7, 35, 20], ⟨167, true, (24663/250000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (24663/250000)⟩, ⟨379, true, (60871/500000)⟩, ⟨357, true, (38419/250000)⟩, ⟨47, true, (63489/500000)⟩, ⟨39, true, (66421/500000)⟩, ⟨37, true, (94759/1000000)⟩, ⟨379, true, (116491/1000000)⟩, ⟨149, true, (783/8000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 28, 38, 11, 51, 31, 14], ⟨137, true, (154451/1000000)⟩⟩, ⟨.polynomial 17, [69, 31, 62, 2, 10, 33, 21], ⟨79, true, (47369/500000)⟩⟩, ⟨.polynomial 18, [62, 0, 34], ⟨59, true, (140369/500000)⟩⟩, ⟨.polynomial 19, [24, 4, 13], ⟨347, false, (614349/1000000)⟩⟩, ⟨.polynomial 20, [6, 5, 36], ⟨359, true, (184209/500000)⟩⟩, ⟨.polynomial 21, [41, 15, 33], ⟨469, true, (289239/1000000)⟩⟩, ⟨.polynomial 22, [67], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 23, [60], ⟨145, false, (153/500)⟩⟩]
def state2 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨469, true, (289239/1000000)⟩, ⟨359, true, (184209/500000)⟩, ⟨347, false, (614349/1000000)⟩, ⟨59, true, (140369/500000)⟩, ⟨79, true, (47369/500000)⟩, ⟨137, true, (154451/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [35, 60, 72, 75, 68, 10, 49], ⟨567, true, (99723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [35, 47, 68, 12, 6, 48, 42], ⟨579, true, (116187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [34, 0, 8, 70, 74, 52, 4], ⟨467, true, (30163/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [33, 49, 10, 62, 60, 18], ⟨479, true, (104791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 50, 11, 63, 7, 51, 45], ⟨579, true, (122223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [9, 2, 60, 65, 66, 12], ⟨136, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [10, 3, 61, 66, 63, 15], ⟨369, true, (61743/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [36, 9, 0, 67, 37, 22], ⟨146, false, (319789/500000)⟩⟩]
def state3 : List Endpoint := [⟨146, false, (319789/500000)⟩, ⟨369, true, (61743/500000)⟩, ⟨136, true, (64219/500000)⟩, ⟨579, true, (122223/1000000)⟩, ⟨479, true, (104791/1000000)⟩, ⟨467, true, (30163/250000)⟩, ⟨579, true, (116187/1000000)⟩, ⟨567, true, (99723/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨146, false, (319789/500000)⟩, ⟨369, true, (61743/500000)⟩, ⟨136, true, (64219/500000)⟩, ⟨579, true, (122223/1000000)⟩, ⟨479, true, (104791/1000000)⟩, ⟨467, true, (30163/250000)⟩, ⟨567, true, (99723/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨469, true, (289239/1000000)⟩, ⟨167, true, (24663/250000)⟩, ⟨379, true, (60871/500000)⟩, ⟨357, true, (38419/250000)⟩, ⟨149, true, (783/8000)⟩, ⟨139, true, (19693/200000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 16, 17, 18, 23, 24, 28, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 49, 50, 54, 55, 56, 57, 59, 62, 63, 65, 66, 68, 69, 70, 72, 74, 76, 77, 80, 82, 83, 84, 85, 88] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [21, 9, 1, 41, 21], ⟨469, false, (155711/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,1, true⟩, [22, 10, 2, 42, 21, 8, 31], ⟨156, false, (342569/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [20, 5, 13, 14, 10, 49, 47], ⟨17, true, (153263/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [21, 6, 14, 15, 22, 19], ⟨378, false, (559503/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 32, 41, 42, 47, 39, 38], ⟨456, true, (9807/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 32, 9, 10, 47, 7, 19], ⟨137, true, (19243/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [5, 33, 10, 11, 45, 7], ⟨379, true, (311/2500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [5, 17, 13, 38, 58, 15, 57], ⟨37, true, (167793/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (167793/1000000)⟩, ⟨379, true, (311/2500)⟩, ⟨137, true, (19243/100000)⟩, ⟨456, true, (9807/100000)⟩, ⟨378, false, (559503/1000000)⟩, ⟨17, true, (153263/1000000)⟩, ⟨156, false, (342569/500000)⟩, ⟨469, false, (155711/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [54, 5, 39], ⟨15, true, (339263/1000000)⟩⟩, ⟨.polynomial 25, [31, 3, 41], ⟨347, false, (118213/200000)⟩⟩, ⟨.polynomial 26, [51, 48, 15], ⟨347, true, (76663/250000)⟩⟩, ⟨.polynomial 27, [64, 53, 19, 26, 37], ⟨123, true, (28039/250000)⟩⟩, ⟨.polynomial 28, [64, 26, 20, 51, 34], ⟨39, true, (63063/250000)⟩⟩, ⟨.polynomial 3, [1, 53, 57, 55, 30], ⟨234, true, (21731/200000)⟩⟩, ⟨.polynomial 29, [56, 52, 55, 8, 4], ⟨136, true, (139473/1000000)⟩⟩, ⟨.polynomial 4, [56, 8, 54, 53, 5], ⟨369, true, (128769/1000000)⟩⟩]
def state5 : List Endpoint := [⟨369, true, (128769/1000000)⟩, ⟨136, true, (139473/1000000)⟩, ⟨234, true, (21731/200000)⟩, ⟨39, true, (63063/250000)⟩, ⟨123, true, (28039/250000)⟩, ⟨347, true, (76663/250000)⟩, ⟨347, false, (118213/200000)⟩, ⟨15, true, (339263/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [5, 29, 55, 48, 38], ⟨479, true, (107879/1000000)⟩⟩, ⟨.polynomial 7, [25, 30, 62, 59, 42], ⟨139, true, (121979/1000000)⟩⟩, ⟨.polynomial 8, [57, 48, 0, 51, 36], ⟨149, true, (100779/1000000)⟩⟩, ⟨.polynomial 9, [58, 46, 3, 2, 18], ⟨379, true, (125927/1000000)⟩⟩, ⟨.polynomial 12, [69, 0, 55, 7, 66, 59, 38], ⟨47, true, (143739/1000000)⟩⟩, ⟨.polynomial 13, [72, 53, 67, 63, 13, 57, 46], ⟨357, true, (33131/200000)⟩⟩, ⟨.polynomial 14, [60, 3, 49, 64, 6, 54, 22], ⟨379, true, (134291/1000000)⟩⟩, ⟨.polynomial 17, [74, 52, 14, 0, 31, 26, 43], ⟨79, true, (135917/1000000)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (135917/1000000)⟩, ⟨379, true, (134291/1000000)⟩, ⟨357, true, (33131/200000)⟩, ⟨47, true, (143739/1000000)⟩, ⟨379, true, (125927/1000000)⟩, ⟨149, true, (100779/1000000)⟩, ⟨139, true, (121979/1000000)⟩, ⟨479, true, (107879/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [70, 0, 27], ⟨59, true, (17557/50000)⟩⟩, ⟨.polynomial 20, [3, 2, 28], ⟨359, true, (422169/1000000)⟩⟩, ⟨.polynomial 21, [31, 9, 53], ⟨469, true, (321531/1000000)⟩⟩, ⟨.polynomial 22, [18], ⟨13, true, (339263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 60, 25, 7, 3, 61, 58], ⟨579, true, (62441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 0, 5, 75, 77, 24, 2], ⟨467, true, (63123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [52, 62, 24, 19, 69, 11], ⟨479, true, (21779/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 63, 25, 20, 5, 64, 61], ⟨579, true, (63963/500000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (63963/500000)⟩, ⟨479, true, (21779/200000)⟩, ⟨467, true, (63123/500000)⟩, ⟨579, true, (62441/500000)⟩, ⟨13, true, (339263/1000000)⟩, ⟨469, true, (321531/1000000)⟩, ⟨359, true, (422169/1000000)⟩, ⟨59, true, (17557/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (63963/500000)⟩, ⟨479, true, (21779/200000)⟩, ⟨467, true, (63123/500000)⟩, ⟨13, true, (339263/1000000)⟩, ⟨469, true, (321531/1000000)⟩, ⟨379, true, (134291/1000000)⟩, ⟨357, true, (33131/200000)⟩, ⟨149, true, (100779/1000000)⟩, ⟨139, true, (121979/1000000)⟩, ⟨136, true, (139473/1000000)⟩, ⟨234, true, (21731/200000)⟩, ⟨347, false, (118213/200000)⟩, ⟨15, true, (339263/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 9, 10, 13, 14, 17, 18, 22, 23, 39, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 2, 36, 39, 37, 5], ⟨369, true, (5213/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [20, 5, 0, 40, 21, 8], ⟨146, false, (316057/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [21, 6, 1, 41, 21], ⟨469, false, (123201/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [19, 3, 8, 9, 6, 15, 46], ⟨17, true, (178757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [20, 4, 9, 10, 21, 18], ⟨378, false, (55237/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 31, 40, 41, 46, 38, 37], ⟨456, true, (12267/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 31, 7, 8, 46, 15, 14], ⟨137, true, (211431/1000000)⟩⟩, ⟨.polynomial 24, [51, 3, 36], ⟨15, true, (364757/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (364757/1000000)⟩, ⟨137, true, (211431/1000000)⟩, ⟨456, true, (12267/125000)⟩, ⟨378, false, (55237/100000)⟩, ⟨17, true, (178757/1000000)⟩, ⟨469, false, (123201/200000)⟩, ⟨146, false, (316057/500000)⟩, ⟨369, true, (5213/40000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [28, 1, 38], ⟨347, false, (17877/31250)⟩⟩, ⟨.polynomial 26, [48, 45, 11], ⟨347, true, (156123/500000)⟩⟩, ⟨.polynomial 27, [59, 50, 13, 20, 34], ⟨123, true, (7551/62500)⟩⟩, ⟨.polynomial 30, [59, 4, 14, 1, 31], ⟨37, true, (188161/1000000)⟩⟩, ⟨.polynomial 3, [1, 50, 54, 52, 27], ⟨234, true, (109823/1000000)⟩⟩, ⟨.polynomial 29, [53, 49, 52, 6, 4], ⟨136, true, (29439/200000)⟩⟩, ⟨.polynomial 4, [53, 19, 51, 50, 5], ⟨369, true, (67327/500000)⟩⟩, ⟨.polynomial 5, [5, 22, 52, 45, 35], ⟨479, true, (54769/500000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (54769/500000)⟩, ⟨369, true, (67327/500000)⟩, ⟨136, true, (29439/200000)⟩, ⟨234, true, (109823/1000000)⟩, ⟨37, true, (188161/1000000)⟩, ⟨123, true, (7551/62500)⟩, ⟨347, true, (156123/500000)⟩, ⟨347, false, (17877/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [19, 23, 59, 56, 39], ⟨139, true, (131121/1000000)⟩⟩, ⟨.polynomial 8, [54, 45, 0, 48, 33], ⟨149, true, (25477/250000)⟩⟩, ⟨.polynomial 13, [65, 48, 62, 58, 6, 52, 41], ⟨357, true, (33799/200000)⟩⟩, ⟨.polynomial 14, [55, 1, 44, 59, 4, 49, 17], ⟨379, true, (136909/1000000)⟩⟩, ⟨.polynomial 17, [67, 47, 12, 0, 23, 20, 38], ⟨79, true, (37881/250000)⟩⟩, ⟨.polynomial 31, [24, 44, 61], ⟨34, true, (140137/500000)⟩⟩, ⟨.polynomial 20, [3, 2, 22], ⟨359, true, (43383/100000)⟩⟩, ⟨.polynomial 21, [25, 7, 48], ⟨469, true, (20549/62500)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (20549/62500)⟩, ⟨359, true, (43383/100000)⟩, ⟨34, true, (140137/500000)⟩, ⟨79, true, (37881/250000)⟩, ⟨379, true, (136909/1000000)⟩, ⟨357, true, (33799/200000)⟩, ⟨149, true, (25477/250000)⟩, ⟨139, true, (131121/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [16], ⟨13, true, (364757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [46, 25, 4, 69, 70, 19, 1], ⟨467, true, (127403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [46, 56, 19, 16, 63, 8], ⟨479, true, (5497/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 57, 20, 17, 4, 58, 55], ⟨579, true, (129163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 2, 64, 67, 65, 8], ⟨369, true, (3377/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [48, 5, 0, 68, 49, 11], ⟨146, false, (39189/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [49, 6, 1, 69, 49], ⟨469, false, (489/800)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 3, 11, 12, 6, 23, 74], ⟨17, true, (94513/500000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (94513/500000)⟩, ⟨469, false, (489/800)⟩, ⟨146, false, (39189/62500)⟩, ⟨369, true, (3377/25000)⟩, ⟨579, true, (129163/1000000)⟩, ⟨479, true, (5497/50000)⟩, ⟨467, true, (127403/1000000)⟩, ⟨13, true, (364757/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨17, true, (94513/500000)⟩, ⟨469, false, (489/800)⟩, ⟨146, false, (39189/62500)⟩, ⟨579, true, (129163/1000000)⟩, ⟨479, true, (5497/50000)⟩, ⟨467, true, (127403/1000000)⟩, ⟨13, true, (364757/1000000)⟩, ⟨34, true, (140137/500000)⟩, ⟨379, true, (136909/1000000)⟩, ⟨357, true, (33799/200000)⟩, ⟨149, true, (25477/250000)⟩, ⟨139, true, (131121/1000000)⟩, ⟨136, true, (29439/200000)⟩, ⟨234, true, (109823/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 6, 7, 10, 12, 13, 14, 15, 18, 19, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [17, 3, 8, 9, 18, 15], ⟨378, false, (275419/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 27, 36, 37, 42, 34, 33], ⟨456, true, (1963/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 27, 6, 7, 42, 14, 13], ⟨137, true, (54913/250000)⟩⟩, ⟨.polynomial 24, [47, 3, 32], ⟨15, true, (187513/500000)⟩⟩, ⟨.polynomial 25, [25, 1, 34], ⟨347, false, (563843/1000000)⟩⟩, ⟨.polynomial 26, [44, 41, 10], ⟨347, true, (313403/1000000)⟩⟩, ⟨.polynomial 27, [54, 46, 12, 19, 30], ⟨123, true, (7789/62500)⟩⟩, ⟨.polynomial 30, [14, 4, 13, 1, 28], ⟨37, true, (200661/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (200661/1000000)⟩, ⟨123, true, (7789/62500)⟩, ⟨347, true, (313403/1000000)⟩, ⟨347, false, (563843/1000000)⟩, ⟨15, true, (187513/500000)⟩, ⟨137, true, (54913/250000)⟩, ⟨456, true, (1963/20000)⟩, ⟨378, false, (275419/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [1, 46, 50, 48, 24], ⟨234, true, (1724/15625)⟩⟩, ⟨.polynomial 29, [49, 45, 48, 6, 4], ⟨136, true, (150697/1000000)⟩⟩, ⟨.polynomial 4, [49, 18, 47, 46, 5], ⟨369, true, (137049/1000000)⟩⟩, ⟨.polynomial 5, [5, 21, 48, 41, 32], ⟨479, true, (4403/40000)⟩⟩, ⟨.polynomial 7, [18, 22, 55, 52, 35], ⟨139, true, (3377/25000)⟩⟩, ⟨.polynomial 8, [50, 41, 0, 44, 30], ⟨149, true, (102397/1000000)⟩⟩, ⟨.polynomial 13, [61, 44, 58, 54, 6, 48, 37], ⟨357, true, (85523/500000)⟩⟩, ⟨.polynomial 14, [51, 1, 40, 55, 4, 45, 17], ⟨379, true, (8653/62500)⟩⟩]
def state13 : List Endpoint := [⟨379, true, (8653/62500)⟩, ⟨357, true, (85523/500000)⟩, ⟨149, true, (102397/1000000)⟩, ⟨139, true, (3377/25000)⟩, ⟨479, true, (4403/40000)⟩, ⟨369, true, (137049/1000000)⟩, ⟨136, true, (150697/1000000)⟩, ⟨234, true, (1724/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [56, 41, 2, 52, 3, 21, 36], ⟨167, true, (54373/500000)⟩⟩, ⟨.polynomial 31, [23, 40, 57], ⟨34, true, (38221/125000)⟩⟩, ⟨.polynomial 20, [3, 2, 21], ⟨359, true, (438657/1000000)⟩⟩, ⟨.polynomial 32, [49, 24, 2], ⟨146, true, (329149/1000000)⟩⟩, ⟨.polynomial 21, [25, 8, 45], ⟨469, true, (165239/500000)⟩⟩, ⟨.polynomial 22, [17], ⟨13, true, (187513/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 51, 22, 66, 67, 20, 2], ⟨467, true, (127751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [44, 53, 20, 17, 60, 9], ⟨479, true, (441/4000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (441/4000)⟩, ⟨467, true, (127751/1000000)⟩, ⟨13, true, (187513/500000)⟩, ⟨469, true, (165239/500000)⟩, ⟨146, true, (329149/1000000)⟩, ⟨359, true, (438657/1000000)⟩, ⟨34, true, (38221/125000)⟩, ⟨167, true, (54373/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 54, 21, 18, 5, 55, 52], ⟨579, true, (5187/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [20, 2, 61, 64, 62, 9], ⟨369, true, (137303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [46, 5, 0, 65, 47, 12], ⟨146, false, (78081/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [47, 6, 1, 66, 47], ⟨469, false, (609027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 3, 12, 13, 6, 24, 71], ⟨17, true, (193423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [46, 4, 13, 14, 47, 44], ⟨378, false, (110027/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 56, 65, 66, 71, 63, 62], ⟨456, true, (98157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 56, 7, 8, 71, 21, 18], ⟨137, true, (44651/200000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (44651/200000)⟩, ⟨456, true, (98157/1000000)⟩, ⟨378, false, (110027/200000)⟩, ⟨17, true, (193423/1000000)⟩, ⟨469, false, (609027/1000000)⟩, ⟨146, false, (78081/125000)⟩, ⟨369, true, (137303/1000000)⟩, ⟨579, true, (5187/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨137, true, (44651/200000)⟩, ⟨456, true, (98157/1000000)⟩, ⟨17, true, (193423/1000000)⟩, ⟨146, false, (78081/125000)⟩, ⟨579, true, (5187/40000)⟩, ⟨467, true, (127751/1000000)⟩, ⟨13, true, (187513/500000)⟩, ⟨34, true, (38221/125000)⟩, ⟨379, true, (8653/62500)⟩, ⟨149, true, (102397/1000000)⟩, ⟨234, true, (1724/15625)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 5, 7, 9, 10, 14, 16, 18, 23, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [41, 2, 26], ⟨15, true, (379423/1000000)⟩⟩, ⟨.polynomial 25, [19, 1, 28], ⟨347, false, (7003/12500)⟩⟩, ⟨.polynomial 26, [38, 35, 7], ⟨347, true, (313751/1000000)⟩⟩, ⟨.polynomial 27, [48, 40, 9, 13, 24], ⟨123, true, (31549/250000)⟩⟩, ⟨.polynomial 30, [11, 4, 10, 1, 22], ⟨37, true, (6629/31250)⟩⟩, ⟨.polynomial 3, [1, 40, 44, 42, 18], ⟨234, true, (27637/250000)⟩⟩, ⟨.polynomial 29, [43, 39, 42, 6, 4], ⟨136, true, (19033/125000)⟩⟩, ⟨.polynomial 4, [43, 15, 41, 40, 5], ⟨369, true, (69093/500000)⟩⟩]
def state16 : List Endpoint := [⟨369, true, (69093/500000)⟩, ⟨136, true, (19033/125000)⟩, ⟨234, true, (27637/250000)⟩, ⟨37, true, (6629/31250)⟩, ⟨123, true, (31549/250000)⟩, ⟨347, true, (313751/1000000)⟩, ⟨347, false, (7003/12500)⟩, ⟨15, true, (379423/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [5, 17, 42, 35, 26], ⟨479, true, (11029/100000)⟩⟩, ⟨.polynomial 7, [15, 18, 49, 46, 29], ⟨139, true, (136713/1000000)⟩⟩, ⟨.polynomial 8, [44, 35, 0, 38, 24], ⟨149, true, (102599/1000000)⟩⟩, ⟨.polynomial 13, [55, 38, 52, 48, 6, 42, 31], ⟨357, true, (172927/1000000)⟩⟩, ⟨.polynomial 14, [45, 1, 34, 49, 4, 39, 15], ⟨379, true, (69587/500000)⟩⟩, ⟨.polynomial 15, [50, 35, 2, 46, 3, 18, 30], ⟨167, true, (109073/1000000)⟩⟩, ⟨.polynomial 31, [20, 34, 51], ⟨34, true, (316037/1000000)⟩⟩, ⟨.polynomial 20, [3, 2, 19], ⟨359, true, (27611/62500)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (27611/62500)⟩, ⟨34, true, (316037/1000000)⟩, ⟨167, true, (109073/1000000)⟩, ⟨379, true, (69587/500000)⟩, ⟨357, true, (172927/1000000)⟩, ⟨149, true, (102599/1000000)⟩, ⟨139, true, (136713/1000000)⟩, ⟨479, true, (11029/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [43, 21, 2], ⟨146, true, (10307/31250)⟩⟩, ⟨.polynomial 21, [22, 8, 39], ⟨469, true, (331041/1000000)⟩⟩, ⟨.polynomial 22, [17], ⟨13, true, (379423/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 45, 21, 60, 61, 20, 2], ⟨467, true, (63941/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [38, 47, 20, 17, 54, 9], ⟨479, true, (110363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 48, 21, 18, 5, 49, 46], ⟨579, true, (65003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [20, 2, 55, 58, 56, 9], ⟨369, true, (138307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [40, 5, 0, 59, 41, 12], ⟨146, false, (623577/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, false, (623577/1000000)⟩, ⟨369, true, (138307/1000000)⟩, ⟨579, true, (65003/500000)⟩, ⟨479, true, (110363/1000000)⟩, ⟨467, true, (63941/500000)⟩, ⟨13, true, (379423/1000000)⟩, ⟨469, true, (331041/1000000)⟩, ⟨146, true, (10307/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [41, 6, 1, 60, 41], ⟨469, false, (608023/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 3, 12, 13, 6, 24, 65], ⟨17, true, (195391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [40, 4, 13, 14, 41, 38], ⟨378, false, (274861/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 50, 59, 60, 65, 57, 56], ⟨456, true, (1227/12500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 50, 7, 8, 65, 21, 18], ⟨137, true, (8991/40000)⟩⟩, ⟨.polynomial 24, [70, 3, 55], ⟨15, true, (381391/1000000)⟩⟩, ⟨.polynomial 25, [48, 1, 57], ⟨347, false, (1746/3125)⟩⟩, ⟨.polynomial 26, [67, 64, 11], ⟨347, true, (156941/500000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (156941/500000)⟩, ⟨347, false, (1746/3125)⟩, ⟨15, true, (381391/1000000)⟩, ⟨137, true, (8991/40000)⟩, ⟨456, true, (1227/12500)⟩, ⟨378, false, (274861/500000)⟩, ⟨17, true, (195391/1000000)⟩, ⟨469, false, (608023/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [77, 69, 13, 26, 53], ⟨123, true, (12687/100000)⟩⟩, ⟨.polynomial 30, [18, 4, 14, 1, 51], ⟨37, true, (108461/500000)⟩⟩, ⟨.polynomial 3, [1, 69, 73, 71, 47], ⟨234, true, (110639/1000000)⟩⟩, ⟨.polynomial 29, [72, 68, 71, 6, 4], ⟨136, true, (152931/1000000)⟩⟩, ⟨.polynomial 4, [72, 23, 70, 69, 5], ⟨369, true, (138683/1000000)⟩⟩, ⟨.polynomial 5, [5, 26, 71, 64, 55], ⟨479, true, (55189/500000)⟩⟩, ⟨.polynomial 7, [19, 27, 78, 75, 58], ⟨139, true, (137413/1000000)⟩⟩, ⟨.polynomial 8, [73, 64, 0, 67, 53], ⟨149, true, (51343/500000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (51343/500000)⟩, ⟨139, true, (137413/1000000)⟩, ⟨479, true, (55189/500000)⟩, ⟨369, true, (138683/1000000)⟩, ⟨136, true, (152931/1000000)⟩, ⟨234, true, (110639/1000000)⟩, ⟨37, true, (108461/500000)⟩, ⟨123, true, (12687/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨149, true, (51343/500000)⟩, ⟨139, true, (137413/1000000)⟩, ⟨479, true, (55189/500000)⟩, ⟨369, true, (138683/1000000)⟩, ⟨136, true, (152931/1000000)⟩, ⟨234, true, (110639/1000000)⟩, ⟨37, true, (108461/500000)⟩, ⟨347, true, (156941/500000)⟩, ⟨347, false, (1746/3125)⟩, ⟨15, true, (381391/1000000)⟩, ⟨137, true, (8991/40000)⟩, ⟨456, true, (1227/12500)⟩, ⟨17, true, (195391/1000000)⟩, ⟨146, false, (623577/1000000)⟩, ⟨579, true, (65003/500000)⟩, ⟨467, true, (63941/500000)⟩, ⟨13, true, (379423/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 18, 20, 21, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [50, 33, 47, 43, 6, 37, 26], ⟨357, true, (173713/1000000)⟩⟩, ⟨.polynomial 14, [40, 1, 29, 44, 4, 34, 14], ⟨379, true, (279/2000)⟩⟩, ⟨.polynomial 15, [45, 30, 2, 41, 3, 17, 25], ⟨167, true, (109211/1000000)⟩⟩, ⟨.polynomial 31, [19, 29, 46], ⟨34, true, (160217/500000)⟩⟩, ⟨.polynomial 20, [3, 2, 18], ⟨359, true, (443219/1000000)⟩⟩, ⟨.polynomial 32, [38, 20, 2], ⟨146, true, (330093/1000000)⟩⟩, ⟨.polynomial 21, [21, 8, 34], ⟨469, true, (16563/50000)⟩⟩, ⟨.polynomial 22, [16], ⟨13, true, (381391/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (381391/1000000)⟩, ⟨469, true, (16563/50000)⟩, ⟨146, true, (330093/1000000)⟩, ⟨359, true, (443219/1000000)⟩, ⟨34, true, (160217/500000)⟩, ⟨167, true, (109211/1000000)⟩, ⟨379, true, (279/2000)⟩, ⟨357, true, (173713/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [33, 40, 20, 55, 56, 19, 2], ⟨467, true, (1999/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [33, 42, 19, 16, 49, 9], ⟨479, true, (110409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 43, 20, 17, 5, 44, 41], ⟨579, true, (130159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 2, 50, 53, 51, 9], ⟨369, true, (138737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [35, 5, 0, 54, 36, 12], ⟨146, false, (623119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [36, 6, 1, 55, 36], ⟨469, false, (607593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 3, 12, 13, 6, 23, 60], ⟨17, true, (98139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [35, 4, 13, 14, 36, 33], ⟨378, false, (137383/250000)⟩⟩]
def state22 : List Endpoint := [⟨378, false, (137383/250000)⟩, ⟨17, true, (98139/500000)⟩, ⟨469, false, (607593/1000000)⟩, ⟨146, false, (623119/1000000)⟩, ⟨369, true, (138737/1000000)⟩, ⟨579, true, (130159/1000000)⟩, ⟨479, true, (110409/1000000)⟩, ⟨467, true, (1999/15625)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 45, 54, 55, 60, 52, 51], ⟨456, true, (49081/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 45, 7, 8, 60, 21, 18], ⟨137, true, (9017/40000)⟩⟩, ⟨.polynomial 24, [65, 3, 50], ⟨15, true, (191139/500000)⟩⟩, ⟨.polynomial 25, [43, 1, 52], ⟨347, false, (55807/100000)⟩⟩, ⟨.polynomial 26, [62, 59, 11], ⟨347, true, (19621/62500)⟩⟩, ⟨.polynomial 27, [72, 64, 13, 26, 48], ⟨123, true, (127171/1000000)⟩⟩, ⟨.polynomial 30, [18, 4, 14, 1, 46], ⟨37, true, (43803/200000)⟩⟩, ⟨.polynomial 3, [1, 64, 68, 66, 42], ⟨234, true, (110679/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (110679/1000000)⟩, ⟨37, true, (43803/200000)⟩, ⟨123, true, (127171/1000000)⟩, ⟨347, true, (19621/62500)⟩, ⟨347, false, (55807/100000)⟩, ⟨15, true, (191139/500000)⟩, ⟨137, true, (9017/40000)⟩, ⟨456, true, (49081/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [67, 63, 66, 6, 4], ⟨136, true, (76609/500000)⟩⟩, ⟨.polynomial 4, [67, 23, 65, 64, 5], ⟨369, true, (138899/1000000)⟩⟩, ⟨.polynomial 5, [5, 26, 66, 59, 50], ⟨479, true, (22083/200000)⟩⟩, ⟨.polynomial 7, [19, 27, 73, 70, 53], ⟨139, true, (5509/40000)⟩⟩, ⟨.polynomial 8, [68, 59, 0, 62, 48], ⟨149, true, (25681/250000)⟩⟩, ⟨.polynomial 13, [79, 62, 76, 72, 6, 66, 55], ⟨357, true, (21757/125000)⟩⟩, ⟨.polynomial 14, [69, 1, 58, 73, 4, 63, 17], ⟨379, true, (3491/25000)⟩⟩, ⟨.polynomial 15, [74, 59, 2, 70, 3, 22, 54], ⟨167, true, (13659/125000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (13659/125000)⟩, ⟨379, true, (3491/25000)⟩, ⟨357, true, (21757/125000)⟩, ⟨149, true, (25681/250000)⟩, ⟨139, true, (5509/40000)⟩, ⟨479, true, (22083/200000)⟩, ⟨369, true, (138899/1000000)⟩, ⟨136, true, (76609/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨167, true, (13659/125000)⟩, ⟨379, true, (3491/25000)⟩, ⟨357, true, (21757/125000)⟩, ⟨149, true, (25681/250000)⟩, ⟨139, true, (5509/40000)⟩, ⟨479, true, (22083/200000)⟩, ⟨136, true, (76609/500000)⟩, ⟨234, true, (110679/1000000)⟩, ⟨347, true, (19621/62500)⟩, ⟨347, false, (55807/100000)⟩, ⟨15, true, (191139/500000)⟩, ⟨137, true, (9017/40000)⟩, ⟨456, true, (49081/500000)⟩, ⟨17, true, (98139/500000)⟩, ⟨579, true, (130159/1000000)⟩, ⟨467, true, (1999/15625)⟩, ⟨13, true, (381391/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 14, 15, 17, 21, 23, 24, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 31, [16, 26, 43], ⟨34, true, (161201/500000)⟩⟩, ⟨.polynomial 20, [3, 2, 15], ⟨359, true, (88771/200000)⟩⟩, ⟨.polynomial 32, [35, 17, 2], ⟨146, true, (10319/31250)⟩⟩, ⟨.polynomial 21, [18, 8, 31], ⟨469, true, (331351/1000000)⟩⟩, ⟨.polynomial 22, [14], ⟨13, true, (191139/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [30, 37, 18, 52, 53, 17, 2], ⟨467, true, (3199/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [30, 39, 17, 14, 46, 9], ⟨479, true, (110429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 40, 18, 15, 5, 41, 38], ⟨579, true, (130227/1000000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (130227/1000000)⟩, ⟨479, true, (110429/1000000)⟩, ⟨467, true, (3199/25000)⟩, ⟨13, true, (191139/500000)⟩, ⟨469, true, (331351/1000000)⟩, ⟨146, true, (10319/31250)⟩, ⟨359, true, (88771/200000)⟩, ⟨34, true, (161201/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 2, 47, 50, 48, 9], ⟨369, true, (69461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [32, 5, 0, 51, 33, 12], ⟨146, false, (622921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [33, 6, 1, 52, 33], ⟨469, false, (37963/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 3, 12, 13, 6, 21, 57], ⟨17, true, (7867/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [32, 4, 13, 14, 33, 30], ⟨378, false, (68681/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [0, 42, 51, 52, 57, 49, 48], ⟨456, true, (98163/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 42, 7, 8, 57, 20, 18], ⟨137, true, (14107/62500)⟩⟩, ⟨.polynomial 24, [62, 3, 47], ⟨15, true, (15307/40000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (15307/40000)⟩, ⟨137, true, (14107/62500)⟩, ⟨456, true, (98163/1000000)⟩, ⟨378, false, (68681/125000)⟩, ⟨17, true, (7867/40000)⟩, ⟨469, false, (37963/62500)⟩, ⟨146, false, (622921/1000000)⟩, ⟨369, true, (69461/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [40, 1, 49], ⟨347, false, (557783/1000000)⟩⟩, ⟨.polynomial 26, [59, 56, 11], ⟨347, true, (7849/25000)⟩⟩, ⟨.polynomial 27, [69, 61, 13, 25, 45], ⟨123, true, (63653/500000)⟩⟩, ⟨.polynomial 30, [18, 4, 14, 1, 43], ⟨37, true, (43991/200000)⟩⟩, ⟨.polynomial 3, [1, 61, 65, 63, 39], ⟨234, true, (110697/1000000)⟩⟩, ⟨.polynomial 29, [64, 60, 63, 6, 4], ⟨136, true, (2396/15625)⟩⟩, ⟨.polynomial 4, [64, 23, 62, 61, 5], ⟨369, true, (69497/500000)⟩⟩, ⟨.polynomial 5, [5, 26, 63, 56, 47], ⟨479, true, (3451/31250)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (3451/31250)⟩, ⟨369, true, (69497/500000)⟩, ⟨136, true, (2396/15625)⟩, ⟨234, true, (110697/1000000)⟩, ⟨37, true, (43991/200000)⟩, ⟨123, true, (63653/500000)⟩, ⟨347, true, (7849/25000)⟩, ⟨347, false, (557783/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [19, 27, 70, 67, 50], ⟨139, true, (27573/200000)⟩⟩, ⟨.polynomial 8, [65, 56, 0, 59, 45], ⟨149, true, (102741/1000000)⟩⟩, ⟨.polynomial 13, [76, 59, 73, 69, 6, 63, 52], ⟨357, true, (17421/100000)⟩⟩, ⟨.polynomial 14, [66, 1, 55, 70, 4, 60, 17], ⟨379, true, (69851/500000)⟩⟩, ⟨.polynomial 15, [71, 56, 2, 67, 3, 22, 51], ⟨167, true, (109299/1000000)⟩⟩, ⟨.polynomial 31, [24, 55, 72], ⟨34, true, (323289/1000000)⟩⟩, ⟨.polynomial 20, [3, 2, 22], ⟨359, true, (444139/1000000)⟩⟩, ⟨.polynomial 32, [64, 25, 2], ⟨146, true, (330259/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (330259/1000000)⟩, ⟨359, true, (444139/1000000)⟩, ⟨34, true, (323289/1000000)⟩, ⟨167, true, (109299/1000000)⟩, ⟨379, true, (69851/500000)⟩, ⟨357, true, (17421/100000)⟩, ⟨149, true, (102741/1000000)⟩, ⟨139, true, (27573/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨146, true, (330259/1000000)⟩, ⟨359, true, (444139/1000000)⟩, ⟨34, true, (323289/1000000)⟩, ⟨379, true, (69851/500000)⟩, ⟨357, true, (17421/100000)⟩, ⟨149, true, (102741/1000000)⟩, ⟨139, true, (27573/200000)⟩, ⟨479, true, (3451/31250)⟩, ⟨136, true, (2396/15625)⟩, ⟨234, true, (110697/1000000)⟩, ⟨347, true, (7849/25000)⟩, ⟨347, false, (557783/1000000)⟩, ⟨15, true, (15307/40000)⟩, ⟨137, true, (14107/62500)⟩, ⟨456, true, (98163/1000000)⟩, ⟨17, true, (7867/40000)⟩, ⟨467, true, (3199/25000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 20, 26, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [16, 7, 26], ⟨469, true, (5178/15625)⟩⟩, ⟨.polynomial 22, [13], ⟨13, true, (15307/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [25, 31, 17, 43, 44, 16, 2], ⟨467, true, (127971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [25, 3, 11, 40, 5, 1], ⟨36, true, (97163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [26, 34, 17, 14, 39, 9], ⟨479, true, (55219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [27, 35, 18, 15, 6, 36, 33], ⟨579, true, (130257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 3, 40, 43, 41, 9], ⟨369, true, (34751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [28, 6, 0, 44, 29, 12], ⟨146, false, (311417/500000)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (311417/500000)⟩, ⟨369, true, (34751/250000)⟩, ⟨579, true, (130257/1000000)⟩, ⟨479, true, (55219/500000)⟩, ⟨36, true, (97163/1000000)⟩, ⟨467, true, (127971/1000000)⟩, ⟨13, true, (15307/40000)⟩, ⟨469, true, (5178/15625)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [29, 7, 1, 45, 29], ⟨469, false, (303663/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [28, 3, 12, 13, 7, 21, 49], ⟨17, true, (196853/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 36, 5, 7, 48, 18, 16], ⟨137, true, (2823/12500)⟩⟩, ⟨.polynomial 24, [52, 1, 40], ⟨15, true, (382853/1000000)⟩⟩, ⟨.polynomial 25, [34, 1, 42], ⟨347, false, (111531/200000)⟩⟩, ⟨.polynomial 26, [50, 47, 10], ⟨347, true, (313971/1000000)⟩⟩, ⟨.polynomial 27, [59, 52, 12, 23, 39], ⟨123, true, (127367/1000000)⟩⟩, ⟨.polynomial 30, [17, 4, 13, 1, 37], ⟨37, true, (110189/500000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (110189/500000)⟩, ⟨123, true, (127367/1000000)⟩, ⟨347, true, (313971/1000000)⟩, ⟨347, false, (111531/200000)⟩, ⟨15, true, (382853/1000000)⟩, ⟨137, true, (2823/12500)⟩, ⟨17, true, (196853/1000000)⟩, ⟨469, false, (303663/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 3, [1, 52, 55, 54, 34], ⟨234, true, (22141/200000)⟩⟩, ⟨.polynomial 29, [55, 51, 54, 6, 4], ⟨136, true, (153401/1000000)⟩⟩, ⟨.polynomial 4, [55, 21, 53, 52, 5], ⟨369, true, (34759/250000)⟩⟩, ⟨.polynomial 5, [5, 24, 54, 49, 41], ⟨479, true, (110439/1000000)⟩⟩, ⟨.polynomial 7, [18, 25, 60, 58, 44], ⟨139, true, (17241/125000)⟩⟩, ⟨.polynomial 8, [56, 49, 0, 52, 40], ⟨149, true, (102749/1000000)⟩⟩, ⟨.polynomial 13, [66, 52, 63, 60, 6, 55, 46], ⟨357, true, (4357/25000)⟩⟩, ⟨.polynomial 14, [57, 1, 49, 61, 4, 53, 15], ⟨379, true, (139729/1000000)⟩⟩]
def state31 : List Endpoint := [⟨379, true, (139729/1000000)⟩, ⟨357, true, (4357/25000)⟩, ⟨149, true, (102749/1000000)⟩, ⟨139, true, (17241/125000)⟩, ⟨479, true, (110439/1000000)⟩, ⟨369, true, (34759/250000)⟩, ⟨136, true, (153401/1000000)⟩, ⟨234, true, (22141/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 15, [62, 50, 2, 58, 3, 21, 45], ⟨167, true, (109311/1000000)⟩⟩, ⟨.polynomial 17, [69, 52, 13, 1, 23, 19, 45], ⟨79, true, (20367/125000)⟩⟩, ⟨.polynomial 31, [24, 50, 64], ⟨34, true, (161843/500000)⟩⟩, ⟨.polynomial 20, [4, 3, 21], ⟨359, true, (222133/500000)⟩⟩, ⟨.polynomial 32, [58, 25, 3], ⟨146, true, (165141/500000)⟩⟩, ⟨.polynomial 21, [26, 9, 55], ⟨469, true, (33141/100000)⟩⟩, ⟨.polynomial 22, [18], ⟨13, true, (382853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [56, 68, 73, 27, 72, 8, 63], ⟨567, true, (51003/500000)⟩⟩]
def state32 : List Endpoint := [⟨567, true, (51003/500000)⟩, ⟨13, true, (382853/1000000)⟩, ⟨469, true, (33141/100000)⟩, ⟨146, true, (165141/500000)⟩, ⟨359, true, (222133/500000)⟩, ⟨34, true, (161843/500000)⟩, ⟨79, true, (20367/125000)⟩, ⟨167, true, (109311/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 61, 22, 73, 74, 46, 3], ⟨467, true, (5119/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [55, 63, 22, 19, 68, 11], ⟨479, true, (55221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 64, 23, 20, 6, 65, 62], ⟨579, true, (13027/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [22, 2, 69, 72, 70, 11], ⟨369, true, (869/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [57, 6, 0, 73, 58, 14], ⟨146, false, (124559/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [58, 7, 1, 74, 58], ⟨469, false, (60729/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 3, 14, 15, 7, 26, 78], ⟨17, true, (49233/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 65, 5, 6, 77, 21, 18], ⟨137, true, (112949/500000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (112949/500000)⟩, ⟨17, true, (49233/250000)⟩, ⟨469, false, (60729/100000)⟩, ⟨146, false, (124559/200000)⟩, ⟨369, true, (869/6250)⟩, ⟨579, true, (13027/100000)⟩, ⟨479, true, (55221/500000)⟩, ⟨467, true, (5119/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨137, true, (112949/500000)⟩, ⟨17, true, (49233/250000)⟩, ⟨146, false, (124559/200000)⟩, ⟨579, true, (13027/100000)⟩, ⟨479, true, (55221/500000)⟩, ⟨467, true, (5119/40000)⟩, ⟨567, true, (51003/500000)⟩, ⟨13, true, (382853/1000000)⟩, ⟨34, true, (161843/500000)⟩, ⟨79, true, (20367/125000)⟩, ⟨379, true, (139729/1000000)⟩, ⟨149, true, (102749/1000000)⟩, ⟨139, true, (17241/125000)⟩, ⟨234, true, (22141/200000)⟩, ⟨456, true, (98163/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 3, 5, 6, 7, 8, 9, 13, 14, 16, 18, 19, 23, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [39, 1, 27], ⟨15, true, (95733/250000)⟩⟩, ⟨.polynomial 33, [40, 10, 4], ⟨59, true, (193103/500000)⟩⟩, ⟨.polynomial 25, [22, 2, 30], ⟨347, false, (557597/1000000)⟩⟩, ⟨.polynomial 26, [38, 35, 8], ⟨347, true, (12559/40000)⟩⟩, ⟨.polynomial 34, [10, 7, 28], ⟨569, true, (81319/250000)⟩⟩, ⟨.polynomial 27, [48, 41, 12, 18, 28], ⟨123, true, (63697/500000)⟩⟩, ⟨.polynomial 30, [14, 6, 13, 2, 26], ⟨37, true, (220567/1000000)⟩⟩, ⟨.polynomial 28, [15, 19, 14, 40, 27], ⟨39, true, (14163/40000)⟩⟩]
def state34 : List Endpoint := [⟨39, true, (14163/40000)⟩, ⟨37, true, (220567/1000000)⟩, ⟨123, true, (63697/500000)⟩, ⟨569, true, (81319/250000)⟩, ⟨347, true, (12559/40000)⟩, ⟨347, false, (557597/1000000)⟩, ⟨59, true, (193103/500000)⟩, ⟨15, true, (95733/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 3, [2, 42, 45, 44, 24], ⟨234, true, (110709/1000000)⟩⟩, ⟨.polynomial 4, [44, 19, 42, 41, 6], ⟨369, true, (27811/200000)⟩⟩, ⟨.polynomial 7, [17, 21, 48, 46, 32], ⟨139, true, (34489/250000)⟩⟩, ⟨.polynomial 8, [44, 37, 0, 40, 28], ⟨149, true, (102753/1000000)⟩⟩, ⟨.polynomial 12, [53, 22, 42, 4, 51, 45, 29], ⟨47, true, (7963/50000)⟩⟩, ⟨.polynomial 13, [55, 41, 52, 49, 6, 44, 35], ⟨357, true, (174311/1000000)⟩⟩, ⟨.polynomial 14, [46, 2, 38, 50, 4, 42, 16], ⟨379, true, (139741/1000000)⟩⟩, ⟨.polynomial 35, [57, 39, 13, 47, 7, 21, 32], ⟨67, true, (37021/250000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (37021/250000)⟩, ⟨379, true, (139741/1000000)⟩, ⟨357, true, (174311/1000000)⟩, ⟨47, true, (7963/50000)⟩, ⟨149, true, (102753/1000000)⟩, ⟨139, true, (34489/250000)⟩, ⟨369, true, (27811/200000)⟩, ⟨234, true, (110709/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [52, 40, 4, 48, 5, 21, 35], ⟨167, true, (27329/250000)⟩⟩, ⟨.polynomial 17, [59, 42, 16, 2, 24, 20, 35], ⟨79, true, (81493/500000)⟩⟩, ⟨.polynomial 36, [5, 19, 46], ⟨14, true, (56149/125000)⟩⟩, ⟨.polynomial 37, [6, 1, 23], ⟨49, true, (27043/62500)⟩⟩, ⟨.polynomial 18, [59, 2, 23], ⟨59, true, (24141/62500)⟩⟩, ⟨.polynomial 20, [7, 6, 24], ⟨359, true, (222161/500000)⟩⟩, ⟨.polynomial 32, [50, 27, 5], ⟨146, true, (330291/1000000)⟩⟩, ⟨.polynomial 22, [22], ⟨13, true, (95733/250000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (95733/250000)⟩, ⟨146, true, (330291/1000000)⟩, ⟨359, true, (222161/500000)⟩, ⟨59, true, (24141/62500)⟩, ⟨49, true, (27043/62500)⟩, ⟨14, true, (56149/125000)⟩, ⟨79, true, (81493/500000)⟩, ⟨167, true, (27329/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨13, true, (95733/250000)⟩, ⟨146, true, (330291/1000000)⟩, ⟨359, true, (222161/500000)⟩, ⟨59, true, (24141/62500)⟩, ⟨49, true, (27043/62500)⟩, ⟨14, true, (56149/125000)⟩, ⟨67, true, (37021/250000)⟩, ⟨379, true, (139741/1000000)⟩, ⟨357, true, (174311/1000000)⟩, ⟨47, true, (7963/50000)⟩, ⟨234, true, (110709/1000000)⟩, ⟨123, true, (63697/500000)⟩, ⟨569, true, (81319/250000)⟩, ⟨347, true, (12559/40000)⟩, ⟨347, false, (557597/1000000)⟩, ⟨15, true, (95733/250000)⟩, ⟨137, true, (112949/500000)⟩, ⟨17, true, (49233/250000)⟩, ⟨456, true, (98163/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 15, 18, 19, 20, 21, 23, 24, 25, 38, 39, 41, 44, 45, 46, 50, 51, 52, 53, 56, 57, 58, 59, 62, 63, 64, 67] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [23, 26, 17, 9, 35, 10, 11], ⟨237, true, (20981/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [23, 26, 18, 34, 35, 19, 2], ⟨467, true, (127977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [23, 28, 18, 15, 4, 29, 26], ⟨579, true, (32569/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [17, 1, 31, 34, 3, 8, 20], ⟨16, true, (56339/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [18, 2, 32, 35, 33, 11], ⟨369, true, (139057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [25, 2, 12, 13, 5, 20, 37], ⟨17, true, (196967/1000000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (196967/1000000)⟩, ⟨369, true, (139057/1000000)⟩, ⟨16, true, (56339/200000)⟩, ⟨579, true, (32569/250000)⟩, ⟨467, true, (127977/1000000)⟩, ⟨237, true, (20981/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-95733/250000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-27043/62500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-56149/125000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-24141/62500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-81319/250000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-56339/200000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-20981/200000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-196967/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-12559/40000),[])]
def factor14 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-37021/250000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-139057/1000000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-330291/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-139741/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (95733/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((95733/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (27043/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((27043/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (56149/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((56149/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (24141/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((24141/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (81319/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((81319/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (56339/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((56339/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (20981/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((20981/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (196967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((196967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (12559/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((12559/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (37021/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((37021/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (139057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((139057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (330291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((330291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨379, true, (139741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((139741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(427303/1000000)), ((31/251),(31657/55000)), ((9458/15625),(220/251)), ((9458/15625),(220/251)), ((9458/15625),(220/251)), ((9458/15625),(220/251)), ((6791/15625),(169471/200000)), ((31/251),(136551/250000)), ((27647/100000),(110777/200000)), ((3163/6250),(156699/200000)), ((750339/1000000),1), ((31/251),(31657/55000)), ((31/251),(266563/1000000)), ((750339/1000000),1)]

def box0 : Box := [((31/251),(427303/1000000)), ((31/251),(31657/55000)), ((508549/1000000),(220/251)), ((23343/55000),(220/251)), ((141047/250000),(220/251)), ((572697/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(108953/250000)), ((296679/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(109901/250000)⟩, ⟨0,2,true,(508549/1000000)⟩, ⟨0,5,true,(140099/250000)⟩, ⟨1,13,true,(296679/500000)⟩, ⟨2,0,false,(427303/1000000)⟩, ⟨2,5,true,(572697/1000000)⟩, ⟨3,4,true,(141047/250000)⟩, ⟨3,12,false,(108953/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(427303/1000000)), ((31/251),(31657/55000)), ((508549/1000000),(220/251)), ((55303/100000),(220/251)), ((141047/250000),(220/251)), ((572697/1000000),(220/251)), ((187051/500000),(220/251)), ((31/251),(28401/50000)), ((31/251),(220/251)), ((31/251),(220/251)), ((683903/1000000),1), ((31/251),(31657/55000)), ((31/251),(13873/50000)), ((184753/250000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(343847/500000)⟩, ⟨4,10,true,(683903/1000000)⟩, ⟨5,3,true,(263021/500000)⟩, ⟨5,12,false,(13873/50000)⟩, ⟨6,3,true,(55303/100000)⟩, ⟨7,13,true,(184753/250000)⟩, ⟨8,7,false,(28401/50000)⟩, ⟨9,6,true,(187051/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(427303/1000000)), ((31/251),(31657/55000)), ((508549/1000000),(220/251)), ((55303/100000),(220/251)), ((141047/250000),(220/251)), ((572697/1000000),(220/251)), ((400763/1000000),(850429/1000000)), ((31/251),(136551/250000)), ((13079/50000),(719711/1000000)), ((47737/200000),(156699/200000)), ((683903/1000000),1), ((31/251),(31657/55000)), ((31/251),(13873/50000)), ((184753/250000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(850429/1000000)⟩, ⟨11,9,true,(69659/500000)⟩, ⟨12,8,true,(13079/50000)⟩, ⟨13,8,false,(719711/1000000)⟩, ⟨14,9,true,(47737/200000)⟩, ⟨15,6,true,(400763/1000000)⟩, ⟨16,7,false,(136551/250000)⟩, ⟨17,9,false,(156699/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(427303/1000000)), ((31/251),(31657/55000)), ((141047/250000),(220/251)), ((292941/500000),(220/251)), ((141047/250000),(220/251)), ((572697/1000000),(220/251)), ((85329/200000),(169471/200000)), ((31/251),(136551/250000)), ((13079/50000),(110777/200000)), ((49119/100000),(156699/200000)), ((365851/500000),1), ((31/251),(31657/55000)), ((31/251),(269619/1000000)), ((184753/250000),1)]
def cutGroup3 : List Cut := [⟨18,8,false,(110777/200000)⟩, ⟨18,9,true,(49119/100000)⟩, ⟨19,2,true,(141047/250000)⟩, ⟨4,10,true,(365851/500000)⟩, ⟨5,3,true,(292941/500000)⟩, ⟨5,12,false,(269619/1000000)⟩, ⟨10,6,false,(169471/200000)⟩, ⟨15,6,true,(85329/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(427303/1000000)), ((31/251),(31657/55000)), ((292941/500000),(220/251)), ((9458/15625),(220/251)), ((292941/500000),(220/251)), ((292941/500000),(220/251)), ((85329/200000),(169471/200000)), ((31/251),(136551/250000)), ((267273/1000000),(110777/200000)), ((496883/1000000),(156699/200000)), ((750339/1000000),1), ((31/251),(31657/55000)), ((31/251),(266563/1000000)), ((184753/250000),1)]
def cutGroup4 : List Cut := [⟨20,8,true,(267273/1000000)⟩, ⟨18,9,true,(496883/1000000)⟩, ⟨21,5,true,(292941/500000)⟩, ⟨22,4,true,(292941/500000)⟩, ⟨23,2,true,(292941/500000)⟩, ⟨4,10,true,(750339/1000000)⟩, ⟨5,3,true,(9458/15625)⟩, ⟨5,12,false,(266563/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨7,13,true,(750339/1000000)⟩, ⟨15,6,true,(6791/15625)⟩, ⟨20,8,true,(27647/100000)⟩, ⟨18,9,true,(3163/6250)⟩, ⟨21,5,true,(9458/15625)⟩, ⟨22,4,true,(9458/15625)⟩, ⟨23,2,true,(9458/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  exact coordinate_bounds p hs hstate37


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,9) false, Bracket.fact (2,7,5) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((79302643473827/984390625000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-82910561917/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-108704591201/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((126609767931/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((704730647/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-41802079/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((3621113/69025000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2512572591/86281250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4797880512833/69025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-51427/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-65489640611/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4592176250729/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (2,7,5) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨379, false, (17464391154153/50200000000000)⟩, ⟨378, false, (68545338237/137500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨347, false, (7845940239/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (804235427/984390625)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨39, true, (973848787113/3921875000000)⟩, ⟨37, true, (82910561917/500000000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,7,9) true (17464391154153/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((17464391154153/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (68545338237/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((68545338237/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,9) true (804235427/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((804235427/984390625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (7845940239/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((7845940239/12600200000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (804235427/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((804235427/984390625))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (9458/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-9458/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11276155357/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11276155357/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (973848787113/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-973848787113/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (82910561917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-82910561917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (9458/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9458/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (25440035389/61279296875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-25440035389/61279296875))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (-1,[367, 479]), (1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨3,0,4,1,7⟩
def clause : Clause := [[(-1,[34, 137]), (-1,[13, 347]), (1,[37, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (-1,[457, 39]), (-1,[57, 349]), (1,[47, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    signed_clause hs C16.terms (by simpa [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 32, 27], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [5, 33, 25], ⟨469, false, (630989/1000000)⟩⟩, ⟨.polynomial 2, [34, 25, 31, 28, 7], ⟨369, true, (117541/1000000)⟩⟩, ⟨.polynomial 3, [34, 19, 32, 20, 9], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [35, 14, 30, 0, 4], ⟨467, true, (5109/50000)⟩⟩, ⟨.polynomial 5, [46, 21, 40, 34, 13], ⟨139, true, (21453/200000)⟩⟩, ⟨.polynomial 6, [35, 20, 0, 24, 8], ⟨149, true, (49481/500000)⟩⟩, ⟨.polynomial 7, [50, 24, 44, 40, 49, 29, 16], ⟨357, true, (187673/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (187673/1000000)⟩, ⟨149, true, (49481/500000)⟩, ⟨139, true, (21453/200000)⟩, ⟨467, true, (5109/50000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨369, true, (117541/1000000)⟩, ⟨469, false, (630989/1000000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [34, 1, 18, 41, 5, 25, 7], ⟨379, true, (122631/1000000)⟩⟩, ⟨.polynomial 9, [42, 19, 2, 35, 3, 4, 13], ⟨167, true, (324/3125)⟩⟩, ⟨.polynomial 10, [43, 20, 27, 7, 41, 22, 8], ⟨137, true, (40183/250000)⟩⟩, ⟨.polynomial 11, [43, 37, 6], ⟨347, true, (14409/50000)⟩⟩, ⟨.polynomial 12, [16, 3, 8], ⟨347, false, (591119/1000000)⟩⟩, ⟨.polynomial 13, [5, 4, 26], ⟨359, true, (50413/125000)⟩⟩, ⟨.polynomial 14, [31, 9, 4], ⟨146, true, (14943/50000)⟩⟩, ⟨.polynomial 15, [10, 11, 25], ⟨469, true, (298419/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (298419/1000000)⟩, ⟨146, true, (14943/50000)⟩, ⟨359, true, (50413/125000)⟩, ⟨347, false, (591119/1000000)⟩, ⟨347, true, (14409/50000)⟩, ⟨137, true, (40183/250000)⟩, ⟨167, true, (324/3125)⟩, ⟨379, true, (122631/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [24, 32, 53, 54, 56, 38, 2], ⟨467, true, (15251/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [24, 35, 7, 6, 47, 11], ⟨479, true, (106173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [25, 36, 8, 7, 5, 37, 33], ⟨579, true, (31481/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 2, 46, 52, 53, 9], ⟨136, true, (134473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 3, 47, 53, 50, 12], ⟨369, true, (128479/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [26, 6, 0, 54, 28, 15], ⟨146, false, (627619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [27, 7, 1, 55, 27], ⟨469, false, (59551/100000)⟩⟩]
def state2 : List Endpoint := [⟨469, false, (59551/100000)⟩, ⟨146, false, (627619/1000000)⟩, ⟨369, true, (128479/1000000)⟩, ⟨136, true, (134473/1000000)⟩, ⟨579, true, (31481/250000)⟩, ⟨479, true, (106173/1000000)⟩, ⟨467, true, (15251/125000)⟩, ⟨13, true, (279/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 4, 15, 16, 7, 62, 59], ⟨17, true, (154397/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [26, 36, 50, 51, 59, 45, 44], ⟨456, true, (98691/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 36, 7, 8, 59, 5, 20], ⟨137, true, (40749/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [3, 37, 8, 9, 56, 5], ⟨379, true, (131287/1000000)⟩⟩, ⟨.polynomial 17, [65, 3, 43], ⟨15, true, (340397/1000000)⟩⟩, ⟨.polynomial 18, [61, 55, 11], ⟨347, true, (38501/125000)⟩⟩, ⟨.polynomial 19, [34, 2, 11], ⟨347, false, (579529/1000000)⟩⟩, ⟨.polynomial 20, [74, 4, 14, 23, 34], ⟨37, true, (100223/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (100223/500000)⟩, ⟨347, false, (579529/1000000)⟩, ⟨347, true, (38501/125000)⟩, ⟨15, true, (340397/1000000)⟩, ⟨379, true, (131287/1000000)⟩, ⟨137, true, (40749/200000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨17, true, (154397/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (100223/500000)⟩, ⟨347, false, (579529/1000000)⟩, ⟨347, true, (38501/125000)⟩, ⟨15, true, (340397/1000000)⟩, ⟨379, true, (131287/1000000)⟩, ⟨137, true, (40749/200000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨17, true, (154397/1000000)⟩, ⟨146, false, (627619/1000000)⟩, ⟨579, true, (31481/250000)⟩, ⟨467, true, (15251/125000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (49481/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 15, 25, 34, 35, 36, 38, 39, 41, 42, 46, 47, 49, 50, 52, 54, 58, 60, 61, 62, 64, 65, 67, 69, 71, 72, 75, 76] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 2, [30, 4, 28, 26, 1], ⟨369, true, (66219/500000)⟩⟩, ⟨.polynomial 3, [3, 13, 29, 23, 17], ⟨479, true, (27103/250000)⟩⟩, ⟨.polynomial 21, [13, 22, 34, 29, 19], ⟨139, true, (124609/1000000)⟩⟩, ⟨.polynomial 6, [31, 23, 0, 26, 16], ⟨149, true, (6319/62500)⟩⟩, ⟨.polynomial 7, [40, 26, 37, 35, 4, 29, 22], ⟨357, true, (24169/125000)⟩⟩, ⟨.polynomial 8, [31, 1, 24, 36, 4, 27, 13], ⟨379, true, (68721/500000)⟩⟩, ⟨.polynomial 9, [37, 25, 2, 32, 3, 16, 21], ⟨167, true, (109117/1000000)⟩⟩, ⟨.polynomial 12, [22, 1, 5], ⟨347, false, (114227/200000)⟩⟩]
def state4 : List Endpoint := [⟨347, false, (114227/200000)⟩, ⟨167, true, (109117/1000000)⟩, ⟨379, true, (68721/500000)⟩, ⟨357, true, (24169/125000)⟩, ⟨149, true, (6319/62500)⟩, ⟨139, true, (124609/1000000)⟩, ⟨479, true, (27103/250000)⟩, ⟨369, true, (66219/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 13, [3, 2, 17], ⟨359, true, (228359/500000)⟩⟩, ⟨.polynomial 14, [31, 19, 2], ⟨146, true, (2593/8000)⟩⟩, ⟨.polynomial 15, [20, 8, 29], ⟨469, true, (16171/50000)⟩⟩, ⟨.polynomial 16, [14], ⟨13, true, (340397/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 33, 19, 45, 46, 18, 2], ⟨467, true, (126899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [29, 35, 18, 15, 41, 9], ⟨479, true, (21833/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 36, 19, 16, 5, 37, 34], ⟨579, true, (16449/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 2, 41, 45, 46, 20], ⟨136, true, (146183/1000000)⟩⟩]
def state5 : List Endpoint := [⟨136, true, (146183/1000000)⟩, ⟨579, true, (16449/125000)⟩, ⟨479, true, (21833/200000)⟩, ⟨467, true, (126899/1000000)⟩, ⟨13, true, (340397/1000000)⟩, ⟨469, true, (16171/50000)⟩, ⟨146, true, (2593/8000)⟩, ⟨359, true, (228359/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 3, 42, 46, 44, 10], ⟨369, true, (67693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [32, 6, 0, 47, 33, 13], ⟨146, false, (123993/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [33, 7, 1, 48, 33], ⟨469, false, (588603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [32, 4, 13, 14, 7, 22, 51], ⟨17, true, (11337/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 39, 6, 7, 51, 4, 17], ⟨137, true, (109287/500000)⟩⟩, ⟨.polynomial 22, [37, 0, 43], ⟨347, false, (564921/1000000)⟩⟩, ⟨.polynomial 18, [52, 48, 9], ⟨347, true, (312899/1000000)⟩⟩, ⟨.polynomial 20, [59, 2, 11, 18, 37], ⟨37, true, (226039/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (226039/1000000)⟩, ⟨347, true, (312899/1000000)⟩, ⟨347, false, (564921/1000000)⟩, ⟨137, true, (109287/500000)⟩, ⟨17, true, (11337/62500)⟩, ⟨469, false, (588603/1000000)⟩, ⟨146, false, (123993/200000)⟩, ⟨369, true, (67693/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 23, [55, 50, 54, 3, 2], ⟨136, true, (18779/125000)⟩⟩, ⟨.polynomial 2, [55, 19, 53, 51, 3], ⟨369, true, (219/1600)⟩⟩, ⟨.polynomial 3, [3, 22, 54, 48, 42], ⟨479, true, (109729/1000000)⟩⟩, ⟨.polynomial 21, [15, 47, 59, 54, 44], ⟨139, true, (133261/1000000)⟩⟩, ⟨.polynomial 24, [55, 50, 7, 53, 44], ⟨157, true, (3801/40000)⟩⟩, ⟨.polynomial 6, [57, 49, 1, 52, 42], ⟨149, true, (102173/1000000)⟩⟩, ⟨.polynomial 7, [66, 52, 63, 61, 6, 55, 48], ⟨357, true, (3951/20000)⟩⟩, ⟨.polynomial 8, [57, 1, 50, 62, 5, 53, 13], ⟨379, true, (27993/200000)⟩⟩]
def state7 : List Endpoint := [⟨379, true, (27993/200000)⟩, ⟨357, true, (3951/20000)⟩, ⟨149, true, (102173/1000000)⟩, ⟨157, true, (3801/40000)⟩, ⟨139, true, (133261/1000000)⟩, ⟨479, true, (109729/1000000)⟩, ⟨369, true, (219/1600)⟩, ⟨136, true, (18779/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨379, true, (27993/200000)⟩, ⟨357, true, (3951/20000)⟩, ⟨149, true, (102173/1000000)⟩, ⟨157, true, (3801/40000)⟩, ⟨139, true, (133261/1000000)⟩, ⟨479, true, (109729/1000000)⟩, ⟨136, true, (18779/125000)⟩, ⟨347, true, (312899/1000000)⟩, ⟨347, false, (564921/1000000)⟩, ⟨137, true, (109287/500000)⟩, ⟨17, true, (11337/62500)⟩, ⟨579, true, (16449/125000)⟩, ⟨467, true, (126899/1000000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 17, 19, 38, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [30, 19, 2, 25, 4, 12, 15], ⟨167, true, (111329/1000000)⟩⟩, ⟨.polynomial 25, [33, 11, 4], ⟨15, true, (369417/1000000)⟩⟩, ⟨.polynomial 13, [3, 2, 13], ⟨359, true, (469107/1000000)⟩⟩, ⟨.polynomial 14, [24, 15, 2], ⟨146, true, (82807/250000)⟩⟩, ⟨.polynomial 15, [16, 9, 23], ⟨469, true, (82407/250000)⟩⟩, ⟨.polynomial 16, [3], ⟨13, true, (369417/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [23, 9, 16, 38, 39, 19, 2], ⟨467, true, (128133/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [23, 28, 16, 14, 34, 9], ⟨479, true, (110111/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, true, (110111/1000000)⟩, ⟨467, true, (128133/1000000)⟩, ⟨13, true, (369417/1000000)⟩, ⟨469, true, (82407/250000)⟩, ⟨146, true, (82807/250000)⟩, ⟨359, true, (469107/1000000)⟩, ⟨15, true, (369417/1000000)⟩, ⟨167, true, (111329/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [24, 29, 17, 15, 5, 30, 28], ⟨579, true, (66453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 2, 34, 38, 36, 9], ⟨369, true, (137291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [25, 5, 0, 39, 26, 12], ⟨146, false, (617799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [26, 6, 1, 40, 26], ⟨469, false, (293349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 3, 12, 13, 6, 10, 43], ⟨17, true, (193169/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 32, 5, 6, 43, 19, 17], ⟨137, true, (225331/1000000)⟩⟩, ⟨.polynomial 22, [30, 0, 35], ⟨347, false, (139541/250000)⟩⟩, ⟨.polynomial 18, [44, 40, 8], ⟨347, true, (314133/1000000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (314133/1000000)⟩, ⟨347, false, (139541/250000)⟩, ⟨137, true, (225331/1000000)⟩, ⟨17, true, (193169/1000000)⟩, ⟨469, false, (293349/500000)⟩, ⟨146, false, (617799/1000000)⟩, ⟨369, true, (137291/1000000)⟩, ⟨579, true, (66453/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [52, 2, 10, 0, 32], ⟨37, true, (1913/8000)⟩⟩, ⟨.polynomial 23, [47, 42, 46, 3, 2], ⟨136, true, (19147/125000)⟩⟩, ⟨.polynomial 2, [47, 18, 45, 43, 3], ⟨369, true, (138953/1000000)⟩⟩, ⟨.polynomial 3, [3, 21, 46, 40, 35], ⟨479, true, (22051/200000)⟩⟩, ⟨.polynomial 21, [14, 40, 51, 46, 37], ⟨139, true, (2747/20000)⟩⟩, ⟨.polynomial 24, [47, 42, 7, 45, 37], ⟨157, true, (95977/1000000)⟩⟩, ⟨.polynomial 6, [49, 42, 1, 44, 36], ⟨149, true, (51339/500000)⟩⟩, ⟨.polynomial 7, [58, 44, 55, 53, 6, 47, 41], ⟨357, true, (12481/62500)⟩⟩]
def state10 : List Endpoint := [⟨357, true, (12481/62500)⟩, ⟨149, true, (51339/500000)⟩, ⟨157, true, (95977/1000000)⟩, ⟨139, true, (2747/20000)⟩, ⟨479, true, (22051/200000)⟩, ⟨369, true, (138953/1000000)⟩, ⟨136, true, (19147/125000)⟩, ⟨37, true, (1913/8000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [49, 1, 43, 54, 5, 45, 13], ⟨379, true, (35211/250000)⟩⟩, ⟨.polynomial 9, [55, 44, 2, 50, 4, 18, 40], ⟨167, true, (112229/1000000)⟩⟩, ⟨.polynomial 25, [58, 13, 4], ⟨15, true, (191073/500000)⟩⟩, ⟨.polynomial 13, [3, 2, 18], ⟨359, true, (236723/500000)⟩⟩, ⟨.polynomial 14, [49, 21, 2], ⟨146, true, (166681/500000)⟩⟩, ⟨.polynomial 15, [22, 9, 48], ⟨469, true, (82847/250000)⟩⟩, ⟨.polynomial 16, [3], ⟨13, true, (191073/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 9, 18, 63, 64, 44, 2], ⟨467, true, (25707/200000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (25707/200000)⟩, ⟨13, true, (191073/500000)⟩, ⟨469, true, (82847/250000)⟩, ⟨146, true, (166681/500000)⟩, ⟨359, true, (236723/500000)⟩, ⟨15, true, (191073/500000)⟩, ⟨167, true, (112229/1000000)⟩, ⟨379, true, (35211/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨467, true, (25707/200000)⟩, ⟨13, true, (191073/500000)⟩, ⟨469, true, (82847/250000)⟩, ⟨359, true, (236723/500000)⟩, ⟨15, true, (191073/500000)⟩, ⟨379, true, (35211/250000)⟩, ⟨357, true, (12481/62500)⟩, ⟨149, true, (51339/500000)⟩, ⟨139, true, (2747/20000)⟩, ⟨136, true, (19147/125000)⟩, ⟨347, true, (314133/1000000)⟩, ⟨347, false, (139541/250000)⟩, ⟨137, true, (225331/1000000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 7, 8, 9, 11, 14, 16, 17, 18, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [16, 21, 12, 10, 27, 7], ⟨479, true, (27609/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 22, 13, 11, 4, 23, 21], ⟨579, true, (133367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [13, 2, 27, 31, 29, 7], ⟨369, true, (139099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [18, 5, 0, 32, 19, 10], ⟨146, false, (307901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [19, 6, 1, 33, 19], ⟨469, false, (58489/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [19, 3, 10, 11, 6, 9, 36], ⟨17, true, (24787/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 25, 5, 6, 36, 15, 14], ⟨137, true, (228847/1000000)⟩⟩, ⟨.polynomial 22, [23, 0, 28], ⟨347, false, (69331/125000)⟩⟩]
def state12 : List Endpoint := [⟨347, false, (69331/125000)⟩, ⟨137, true, (228847/1000000)⟩, ⟨17, true, (24787/125000)⟩, ⟨469, false, (58489/100000)⟩, ⟨146, false, (307901/500000)⟩, ⟨369, true, (139099/1000000)⟩, ⟨579, true, (133367/1000000)⟩, ⟨479, true, (27609/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 18, [37, 33, 8], ⟨347, true, (62907/200000)⟩⟩, ⟨.polynomial 26, [45, 2, 10, 0, 25], ⟨37, true, (30691/125000)⟩⟩, ⟨.polynomial 23, [40, 35, 39, 3, 2], ⟨136, true, (154737/1000000)⟩⟩, ⟨.polynomial 2, [40, 16, 38, 36, 3], ⟨369, true, (139981/1000000)⟩⟩, ⟨.polynomial 3, [3, 19, 39, 33, 28], ⟨479, true, (110483/1000000)⟩⟩, ⟨.polynomial 21, [14, 33, 44, 39, 30], ⟨139, true, (17393/125000)⟩⟩, ⟨.polynomial 24, [40, 35, 7, 38, 30], ⟨157, true, (12059/125000)⟩⟩, ⟨.polynomial 6, [42, 35, 1, 37, 29], ⟨149, true, (102899/1000000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (102899/1000000)⟩, ⟨157, true, (12059/125000)⟩, ⟨139, true, (17393/125000)⟩, ⟨479, true, (110483/1000000)⟩, ⟨369, true, (139981/1000000)⟩, ⟨136, true, (154737/1000000)⟩, ⟨37, true, (30691/125000)⟩, ⟨347, true, (62907/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [51, 37, 48, 46, 6, 40, 34], ⟨357, true, (200747/1000000)⟩⟩, ⟨.polynomial 8, [42, 1, 36, 47, 5, 38, 13], ⟨379, true, (14149/100000)⟩⟩, ⟨.polynomial 9, [48, 37, 2, 43, 4, 18, 33], ⟨167, true, (28151/250000)⟩⟩, ⟨.polynomial 25, [51, 13, 4], ⟨15, true, (48471/125000)⟩⟩, ⟨.polynomial 13, [3, 2, 18], ⟨359, true, (118901/250000)⟩⟩, ⟨.polynomial 14, [42, 21, 2], ⟨146, true, (334139/1000000)⟩⟩, ⟨.polynomial 15, [22, 9, 41], ⟨469, true, (166009/500000)⟩⟩, ⟨.polynomial 16, [3], ⟨13, true, (48471/125000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (48471/125000)⟩, ⟨469, true, (166009/500000)⟩, ⟨146, true, (334139/1000000)⟩, ⟨359, true, (118901/250000)⟩, ⟨15, true, (48471/125000)⟩, ⟨167, true, (28151/250000)⟩, ⟨379, true, (14149/100000)⟩, ⟨357, true, (200747/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [41, 9, 18, 56, 57, 37, 2], ⟨467, true, (128689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [41, 46, 18, 16, 52, 9], ⟨479, true, (55281/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [42, 47, 19, 17, 5, 48, 46], ⟨579, true, (33399/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 2, 52, 56, 54, 9], ⟨369, true, (140089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [43, 5, 0, 57, 44, 12], ⟨146, false, (122943/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [44, 6, 1, 58, 44], ⟨469, false, (5839/10000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 3, 12, 13, 6, 10, 61], ⟨17, true, (100343/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 50, 5, 6, 61, 20, 17], ⟨137, true, (23047/100000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (23047/100000)⟩, ⟨17, true, (100343/500000)⟩, ⟨469, false, (5839/10000)⟩, ⟨146, false, (122943/200000)⟩, ⟨369, true, (140089/1000000)⟩, ⟨579, true, (33399/250000)⟩, ⟨479, true, (55281/500000)⟩, ⟨467, true, (128689/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨137, true, (23047/100000)⟩, ⟨17, true, (100343/500000)⟩, ⟨146, false, (122943/200000)⟩, ⟨579, true, (33399/250000)⟩, ⟨467, true, (128689/1000000)⟩, ⟨13, true, (48471/125000)⟩, ⟨379, true, (14149/100000)⟩, ⟨149, true, (102899/1000000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 5, 7, 8, 14, 16, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [11, 0, 16], ⟨347, false, (22121/40000)⟩⟩, ⟨.polynomial 18, [25, 21, 5], ⟨347, true, (314689/1000000)⟩⟩, ⟨.polynomial 26, [33, 2, 7, 0, 13], ⟨37, true, (124191/500000)⟩⟩, ⟨.polynomial 23, [28, 23, 27, 3, 2], ⟨136, true, (19433/125000)⟩⟩, ⟨.polynomial 2, [28, 10, 26, 24, 3], ⟨369, true, (140501/1000000)⟩⟩, ⟨.polynomial 3, [3, 12, 27, 21, 16], ⟨479, true, (5529/50000)⟩⟩, ⟨.polynomial 21, [11, 21, 32, 27, 18], ⟨139, true, (4373/31250)⟩⟩, ⟨.polynomial 24, [28, 23, 7, 26, 18], ⟨157, true, (96701/1000000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (96701/1000000)⟩, ⟨139, true, (4373/31250)⟩, ⟨479, true, (5529/50000)⟩, ⟨369, true, (140501/1000000)⟩, ⟨136, true, (19433/125000)⟩, ⟨37, true, (124191/500000)⟩, ⟨347, true, (314689/1000000)⟩, ⟨347, false, (22121/40000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [30, 23, 1, 25, 17], ⟨149, true, (102997/1000000)⟩⟩, ⟨.polynomial 7, [39, 25, 36, 34, 6, 28, 22], ⟨357, true, (40243/200000)⟩⟩, ⟨.polynomial 8, [30, 1, 24, 35, 5, 26, 12], ⟨379, true, (141833/1000000)⟩⟩, ⟨.polynomial 9, [36, 25, 2, 31, 4, 15, 21], ⟨167, true, (56383/500000)⟩⟩, ⟨.polynomial 25, [39, 13, 4], ⟨15, true, (390387/1000000)⟩⟩, ⟨.polynomial 13, [3, 2, 16], ⟨359, true, (119161/250000)⟩⟩, ⟨.polynomial 14, [30, 18, 2], ⟨146, true, (66891/200000)⟩⟩, ⟨.polynomial 15, [19, 9, 29], ⟨469, true, (332269/1000000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (332269/1000000)⟩, ⟨146, true, (66891/200000)⟩, ⟨359, true, (119161/250000)⟩, ⟨15, true, (390387/1000000)⟩, ⟨167, true, (56383/500000)⟩, ⟨379, true, (141833/1000000)⟩, ⟨357, true, (40243/200000)⟩, ⟨149, true, (102997/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [3], ⟨13, true, (390387/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 9, 18, 44, 45, 25, 2], ⟨467, true, (64377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [29, 34, 18, 16, 40, 9], ⟨479, true, (22123/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 35, 19, 17, 5, 36, 34], ⟨579, true, (66853/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 2, 40, 44, 42, 9], ⟨369, true, (70279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [31, 5, 0, 45, 32, 12], ⟨146, false, (614201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [32, 6, 1, 46, 32], ⟨469, false, (583431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [32, 3, 12, 13, 6, 10, 49], ⟨17, true, (100911/500000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (100911/500000)⟩, ⟨469, false, (583431/1000000)⟩, ⟨146, false, (614201/1000000)⟩, ⟨369, true, (70279/500000)⟩, ⟨579, true, (66853/500000)⟩, ⟨479, true, (22123/200000)⟩, ⟨467, true, (64377/500000)⟩, ⟨13, true, (390387/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 38, 5, 6, 49, 20, 17], ⟨137, true, (115599/500000)⟩⟩, ⟨.polynomial 22, [36, 0, 41], ⟨347, false, (552297/1000000)⟩⟩, ⟨.polynomial 18, [50, 46, 8], ⟨347, true, (157377/500000)⟩⟩, ⟨.polynomial 26, [58, 2, 10, 0, 38], ⟨37, true, (7803/31250)⟩⟩, ⟨.polynomial 23, [53, 48, 52, 3, 2], ⟨136, true, (155791/1000000)⟩⟩, ⟨.polynomial 2, [53, 18, 51, 49, 3], ⟨369, true, (140743/1000000)⟩⟩, ⟨.polynomial 3, [3, 21, 52, 46, 41], ⟨479, true, (110623/1000000)⟩⟩, ⟨.polynomial 21, [14, 46, 57, 52, 43], ⟨139, true, (28061/200000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (28061/200000)⟩, ⟨479, true, (110623/1000000)⟩, ⟨369, true, (140743/1000000)⟩, ⟨136, true, (155791/1000000)⟩, ⟨37, true, (7803/31250)⟩, ⟨347, true, (157377/500000)⟩, ⟨347, false, (552297/1000000)⟩, ⟨137, true, (115599/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [53, 48, 7, 51, 43], ⟨157, true, (24201/250000)⟩⟩, ⟨.polynomial 6, [55, 48, 1, 50, 42], ⟨149, true, (103043/1000000)⟩⟩, ⟨.polynomial 7, [64, 50, 61, 59, 6, 53, 47], ⟨357, true, (20143/100000)⟩⟩, ⟨.polynomial 8, [55, 1, 49, 60, 5, 51, 13], ⟨379, true, (35499/250000)⟩⟩, ⟨.polynomial 9, [61, 50, 2, 56, 4, 18, 46], ⟨167, true, (112841/1000000)⟩⟩, ⟨.polynomial 25, [64, 13, 4], ⟨15, true, (195813/500000)⟩⟩, ⟨.polynomial 13, [3, 2, 18], ⟨359, true, (119283/250000)⟩⟩, ⟨.polynomial 14, [55, 21, 2], ⟨146, true, (66919/200000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (66919/200000)⟩, ⟨359, true, (119283/250000)⟩, ⟨15, true, (195813/500000)⟩, ⟨167, true, (112841/1000000)⟩, ⟨379, true, (35499/250000)⟩, ⟨357, true, (20143/100000)⟩, ⟨149, true, (103043/1000000)⟩, ⟨157, true, (24201/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨146, true, (66919/200000)⟩, ⟨359, true, (119283/250000)⟩, ⟨15, true, (195813/500000)⟩, ⟨379, true, (35499/250000)⟩, ⟨357, true, (20143/100000)⟩, ⟨149, true, (103043/1000000)⟩, ⟨157, true, (24201/250000)⟩, ⟨139, true, (28061/200000)⟩, ⟨479, true, (110623/1000000)⟩, ⟨136, true, (155791/1000000)⟩, ⟨347, true, (157377/500000)⟩, ⟨347, false, (552297/1000000)⟩, ⟨137, true, (115599/500000)⟩, ⟨17, true, (100911/500000)⟩, ⟨467, true, (64377/500000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 22, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [14, 8, 21], ⟨469, true, (332377/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨13, true, (195813/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [21, 8, 15, 36, 37, 17, 2], ⟨467, true, (128783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [21, 26, 15, 13, 32, 8], ⟨479, true, (110639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [22, 27, 16, 14, 5, 28, 26], ⟨579, true, (66879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [16, 2, 32, 36, 34, 8], ⟨369, true, (140771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [23, 5, 0, 37, 24, 11], ⟨146, false, (613967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [24, 6, 1, 38, 24], ⟨469, false, (291609/500000)⟩⟩]
def state21 : List Endpoint := [⟨469, false, (291609/500000)⟩, ⟨146, false, (613967/1000000)⟩, ⟨369, true, (140771/1000000)⟩, ⟨579, true, (66879/500000)⟩, ⟨479, true, (110639/1000000)⟩, ⟨467, true, (128783/1000000)⟩, ⟨13, true, (195813/500000)⟩, ⟨469, true, (332377/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [24, 3, 11, 12, 6, 10, 41], ⟨17, true, (5059/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 30, 5, 6, 41, 18, 16], ⟨137, true, (46307/200000)⟩⟩, ⟨.polynomial 22, [28, 0, 33], ⟨347, false, (13799/25000)⟩⟩, ⟨.polynomial 18, [42, 38, 8], ⟨347, true, (314783/1000000)⟩⟩, ⟨.polynomial 26, [50, 2, 10, 0, 30], ⟨37, true, (250313/1000000)⟩⟩, ⟨.polynomial 23, [45, 40, 44, 3, 2], ⟨136, true, (155943/1000000)⟩⟩, ⟨.polynomial 2, [45, 17, 43, 41, 3], ⟨369, true, (140857/1000000)⟩⟩, ⟨.polynomial 3, [3, 20, 44, 38, 33], ⟨479, true, (110643/1000000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (110643/1000000)⟩, ⟨369, true, (140857/1000000)⟩, ⟨136, true, (155943/1000000)⟩, ⟨37, true, (250313/1000000)⟩, ⟨347, true, (314783/1000000)⟩, ⟨347, false, (13799/25000)⟩, ⟨137, true, (46307/200000)⟩, ⟨17, true, (5059/25000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [14, 38, 49, 44, 35], ⟨139, true, (140479/1000000)⟩⟩, ⟨.polynomial 24, [45, 40, 7, 43, 35], ⟨157, true, (96851/1000000)⟩⟩, ⟨.polynomial 6, [47, 40, 1, 42, 34], ⟨149, true, (12883/125000)⟩⟩, ⟨.polynomial 7, [56, 42, 53, 51, 6, 45, 39], ⟨357, true, (201531/1000000)⟩⟩, ⟨.polynomial 8, [47, 1, 41, 52, 5, 43, 13], ⟨379, true, (14207/100000)⟩⟩, ⟨.polynomial 9, [53, 42, 2, 48, 4, 18, 38], ⟨167, true, (903/8000)⟩⟩, ⟨.polynomial 25, [56, 13, 4], ⟨15, true, (392211/1000000)⟩⟩, ⟨.polynomial 13, [3, 2, 18], ⟨359, true, (477359/1000000)⟩⟩]
def state23 : List Endpoint := [⟨359, true, (477359/1000000)⟩, ⟨15, true, (392211/1000000)⟩, ⟨167, true, (903/8000)⟩, ⟨379, true, (14207/100000)⟩, ⟨357, true, (201531/1000000)⟩, ⟨149, true, (12883/125000)⟩, ⟨157, true, (96851/1000000)⟩, ⟨139, true, (140479/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [47, 21, 2], ⟨146, true, (167329/500000)⟩⟩, ⟨.polynomial 15, [22, 9, 46], ⟨469, true, (166213/500000)⟩⟩, ⟨.polynomial 16, [3], ⟨13, true, (392211/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 9, 18, 61, 62, 42, 2], ⟨467, true, (128797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [46, 51, 18, 16, 57, 9], ⟨479, true, (2213/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 52, 19, 17, 5, 53, 51], ⟨579, true, (66891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 2, 57, 61, 59, 9], ⟨369, true, (140869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [48, 5, 0, 62, 49, 12], ⟨146, false, (613859/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (613859/1000000)⟩, ⟨369, true, (140869/1000000)⟩, ⟨579, true, (66891/500000)⟩, ⟨479, true, (2213/20000)⟩, ⟨467, true, (128797/1000000)⟩, ⟨13, true, (392211/1000000)⟩, ⟨469, true, (166213/500000)⟩, ⟨146, true, (167329/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨146, false, (613859/1000000)⟩, ⟨369, true, (140869/1000000)⟩, ⟨579, true, (66891/500000)⟩, ⟨479, true, (2213/20000)⟩, ⟨467, true, (128797/1000000)⟩, ⟨13, true, (392211/1000000)⟩, ⟨469, true, (166213/500000)⟩, ⟨15, true, (392211/1000000)⟩, ⟨379, true, (14207/100000)⟩, ⟨357, true, (201531/1000000)⟩, ⟨149, true, (12883/125000)⟩, ⟨139, true, (140479/1000000)⟩, ⟨136, true, (155943/1000000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩, ⟨35, true, (9458/15625)⟩, ⟨34, true, (25440035389/61279296875)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 18, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [15, 6, 1, 29, 15], ⟨469, false, (7289/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [15, 3, 9, 10, 6, 8, 32], ⟨17, true, (202613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 21, 5, 6, 32, 14, 13], ⟨137, true, (57923/250000)⟩⟩, ⟨.polynomial 22, [19, 0, 24], ⟨347, false, (551803/1000000)⟩⟩, ⟨.polynomial 18, [33, 29, 8], ⟨347, true, (314797/1000000)⟩⟩, ⟨.polynomial 26, [41, 2, 10, 0, 21], ⟨37, true, (62651/250000)⟩⟩, ⟨.polynomial 23, [36, 31, 35, 3, 2], ⟨136, true, (78007/500000)⟩⟩, ⟨.polynomial 2, [36, 15, 34, 32, 3], ⟨369, true, (140909/1000000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (140909/1000000)⟩, ⟨136, true, (78007/500000)⟩, ⟨37, true, (62651/250000)⟩, ⟨347, true, (314797/1000000)⟩, ⟨347, false, (551803/1000000)⟩, ⟨137, true, (57923/250000)⟩, ⟨17, true, (202613/1000000)⟩, ⟨469, false, (7289/12500)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [3, 18, 35, 29, 24], ⟨479, true, (27663/250000)⟩⟩, ⟨.polynomial 21, [14, 29, 40, 35, 26], ⟨139, true, (70281/500000)⟩⟩, ⟨.polynomial 24, [36, 31, 7, 34, 26], ⟨157, true, (96873/1000000)⟩⟩, ⟨.polynomial 6, [38, 31, 1, 33, 25], ⟨149, true, (4123/40000)⟩⟩, ⟨.polynomial 7, [47, 33, 44, 42, 6, 36, 30], ⟨357, true, (201579/1000000)⟩⟩, ⟨.polynomial 8, [38, 1, 32, 43, 5, 34, 13], ⟨379, true, (28421/200000)⟩⟩, ⟨.polynomial 9, [44, 33, 2, 39, 4, 18, 29], ⟨167, true, (28223/250000)⟩⟩, ⟨.polynomial 25, [47, 13, 4], ⟨15, true, (196243/500000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (196243/500000)⟩, ⟨167, true, (28223/250000)⟩, ⟨379, true, (28421/200000)⟩, ⟨357, true, (201579/1000000)⟩, ⟨149, true, (4123/40000)⟩, ⟨157, true, (96873/1000000)⟩, ⟨139, true, (70281/500000)⟩, ⟨479, true, (27663/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [3, 2, 18], ⟨359, true, (238733/500000)⟩⟩, ⟨.polynomial 14, [38, 21, 2], ⟨146, true, (334689/1000000)⟩⟩, ⟨.polynomial 15, [22, 9, 37], ⟨469, true, (332449/1000000)⟩⟩, ⟨.polynomial 16, [3], ⟨13, true, (196243/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 9, 18, 52, 53, 33, 2], ⟨467, true, (128803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [37, 42, 18, 16, 48, 9], ⟨479, true, (1729/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 43, 19, 17, 5, 44, 42], ⟨579, true, (133793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 2, 48, 52, 50, 9], ⟨369, true, (28183/200000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (28183/200000)⟩, ⟨579, true, (133793/1000000)⟩, ⟨479, true, (1729/15625)⟩, ⟨467, true, (128803/1000000)⟩, ⟨13, true, (196243/500000)⟩, ⟨469, true, (332449/1000000)⟩, ⟨146, true, (334689/1000000)⟩, ⟨359, true, (238733/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [39, 5, 0, 53, 40, 12], ⟨146, false, (613809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [40, 6, 1, 54, 40], ⟨469, false, (291537/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 3, 12, 13, 6, 10, 57], ⟨17, true, (50683/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 46, 5, 6, 57, 20, 17], ⟨137, true, (231767/1000000)⟩⟩, ⟨.polynomial 22, [44, 0, 49], ⟨347, false, (34483/62500)⟩⟩, ⟨.polynomial 27, [65, 19, 9, 56, 45], ⟨39, true, (377343/1000000)⟩⟩, ⟨.polynomial 2, [59, 16, 57, 55, 1], ⟨369, true, (70467/500000)⟩⟩, ⟨.polynomial 21, [11, 51, 62, 57, 48], ⟨139, true, (140601/1000000)⟩⟩]
def state28 : List Endpoint := [⟨139, true, (140601/1000000)⟩, ⟨369, true, (70467/500000)⟩, ⟨39, true, (377343/1000000)⟩, ⟨347, false, (34483/62500)⟩, ⟨137, true, (231767/1000000)⟩, ⟨17, true, (50683/250000)⟩, ⟨469, false, (291537/500000)⟩, ⟨146, false, (613809/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨139, true, (140601/1000000)⟩, ⟨369, true, (70467/500000)⟩, ⟨39, true, (377343/1000000)⟩, ⟨347, false, (34483/62500)⟩, ⟨137, true, (231767/1000000)⟩, ⟨17, true, (50683/250000)⟩, ⟨146, false, (613809/1000000)⟩, ⟨467, true, (128803/1000000)⟩, ⟨379, true, (28421/200000)⟩, ⟨456, true, (98691/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (804235427/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (9458/15625)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (11276155357/63001000000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 11, 18, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [21, 16, 4, 19, 12], ⟨157, true, (24221/250000)⟩⟩, ⟨.polynomial 6, [23, 16, 1, 18, 11], ⟨149, true, (103079/1000000)⟩⟩, ⟨.polynomial 28, [30, 10, 20, 4, 28, 24, 12], ⟨47, true, (166097/1000000)⟩⟩, ⟨.polynomial 8, [23, 1, 17, 28, 4, 19, 9], ⟨379, true, (142121/1000000)⟩⟩, ⟨.polynomial 9, [29, 18, 2, 24, 4, 11, 15], ⟨167, true, (1129/10000)⟩⟩, ⟨.polynomial 29, [2, 10, 21], ⟨14, true, (461829/1000000)⟩⟩, ⟨.polynomial 14, [22, 13, 1], ⟨146, true, (334703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [20, 6, 12, 33, 34, 16, 0], ⟨467, true, (64403/500000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (64403/500000)⟩, ⟨146, true, (334703/1000000)⟩, ⟨14, true, (461829/1000000)⟩, ⟨167, true, (1129/10000)⟩, ⟨379, true, (142121/1000000)⟩, ⟨47, true, (166097/1000000)⟩, ⟨149, true, (103079/1000000)⟩, ⟨157, true, (24221/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 0, 28, 32, 30, 4], ⟨369, true, (140937/1000000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (140937/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-461829/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-140937/1000000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-142121/1000000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-334703/1000000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation10
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation10
def factor10 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor11 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (461829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((461829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (140937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((140937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (142121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((142121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (334703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((334703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation10.terms (by simpa [CoordinateRelation10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(207333/500000)), ((31/251),(31657/55000)), ((642053/1000000),(220/251)), ((642053/1000000),(220/251)), ((642053/1000000),(220/251)), ((642053/1000000),(220/251)), ((467467/1000000),(846733/1000000)), ((31/251),(16931/31250)), ((308061/1000000),(110777/200000)), ((537671/1000000),(156699/200000)), ((791111/1000000),1), ((31/251),(31657/55000)), ((31/251),(2079/8000)), ((791111/1000000),1)]

def box0 : Box := [((31/251),(207333/500000)), ((31/251),(31657/55000)), ((9458/15625),(220/251)), ((621229/1000000),(220/251)), ((9458/15625),(220/251)), ((9458/15625),(220/251)), ((11149/25000),(169471/200000)), ((31/251),(16931/31250)), ((29263/100000),(110777/200000)), ((3163/6250),(156699/200000)), ((767031/1000000),1), ((31/251),(31657/55000)), ((31/251),(10553/40000)), ((767031/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(207333/500000)⟩, ⟨1,10,true,(767031/1000000)⟩, ⟨2,3,true,(621229/1000000)⟩, ⟨2,12,false,(10553/40000)⟩, ⟨3,13,true,(767031/1000000)⟩, ⟨4,6,true,(11149/25000)⟩, ⟨5,8,true,(29263/100000)⟩, ⟨6,7,false,(16931/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(207333/500000)), ((31/251),(31657/55000)), ((621229/1000000),(220/251)), ((316671/500000),(220/251)), ((621229/1000000),(220/251)), ((621229/1000000),(220/251)), ((11149/25000),(169471/200000)), ((31/251),(16931/31250)), ((29263/100000),(110777/200000)), ((1632/3125),(156699/200000)), ((156141/200000),1), ((31/251),(31657/55000)), ((31/251),(130791/500000)), ((156141/200000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(1632/3125)⟩, ⟨8,5,true,(621229/1000000)⟩, ⟨9,4,true,(621229/1000000)⟩, ⟨10,2,true,(621229/1000000)⟩, ⟨1,10,true,(156141/200000)⟩, ⟨2,3,true,(316671/500000)⟩, ⟨2,12,false,(130791/500000)⟩, ⟨3,13,true,(156141/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(207333/500000)), ((31/251),(31657/55000)), ((316671/500000),(220/251)), ((316671/500000),(220/251)), ((316671/500000),(220/251)), ((316671/500000),(220/251)), ((91269/200000),(846733/1000000)), ((31/251),(16931/31250)), ((37857/125000),(110777/200000)), ((266233/500000),(156699/200000)), ((156141/200000),1), ((31/251),(31657/55000)), ((31/251),(130791/500000)), ((156141/200000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(846733/1000000)⟩, ⟨12,6,true,(448849/1000000)⟩, ⟨4,6,true,(91269/200000)⟩, ⟨5,8,true,(37857/125000)⟩, ⟨7,9,true,(266233/500000)⟩, ⟨8,5,true,(316671/500000)⟩, ⟨9,4,true,(316671/500000)⟩, ⟨10,2,true,(316671/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(207333/500000)), ((31/251),(31657/55000)), ((316671/500000),(220/251)), ((642053/1000000),(220/251)), ((316671/500000),(220/251)), ((642053/1000000),(220/251)), ((467467/1000000),(846733/1000000)), ((31/251),(16931/31250)), ((308061/1000000),(110777/200000)), ((537671/1000000),(156699/200000)), ((791111/1000000),1), ((31/251),(31657/55000)), ((31/251),(2079/8000)), ((791111/1000000),1)]
def cutGroup3 : List Cut := [⟨1,10,true,(791111/1000000)⟩, ⟨2,3,true,(642053/1000000)⟩, ⟨2,12,false,(2079/8000)⟩, ⟨3,13,true,(791111/1000000)⟩, ⟨12,6,true,(467467/1000000)⟩, ⟨5,8,true,(308061/1000000)⟩, ⟨7,9,true,(537671/1000000)⟩, ⟨8,5,true,(642053/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨9,4,true,(642053/1000000)⟩, ⟨10,2,true,(642053/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact coordinate_bounds p hbox hs hstate30


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmpm
