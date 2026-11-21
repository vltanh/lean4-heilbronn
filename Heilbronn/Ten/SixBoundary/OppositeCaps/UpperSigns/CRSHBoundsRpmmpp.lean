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

/-! The scalar contradiction of the CR/SH route BoundsRpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpp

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

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    have hp : InTriangle (W 7) (W 1) (W 8) (W 9) := ⟨Bracket.read_sound (b := (1,8,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 1) (W 8) (W 9) := by
      intro hq
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (1,8,6) false
    exact h
  let tb20 := (Bracket.fact (1,8,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨47, false, (2480368117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,7) true (2480368117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((2480368117/3465055000))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.six 0 4 5 1 6 8
def clause : Clause := [[(-1,[156, 48]), (-1,[168, 45]), (1,[568, 14]), (-1,[158, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.quad (0,4,9,1) [6, 7] false
def clause : Clause := [(rel.index facts true).getD []]
end C4

namespace C5
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C5

namespace C6
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C6

namespace C7
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C7

namespace C8
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (-1,[46, 347]), (1,[47, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (-1,[468, 37]), (1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 1 4 6 7 9
def clause : Clause := [[(-1,[467, 159]), (-1,[679, 145]), (1,[479, 156]), (-1,[469, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (9,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(-1,[145, 679]), (1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (0,6,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(1,[136, 47]), (-1,[167, 34]), (-1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 5 1 6 8
def clause : Clause := [[(1,[156, 789]), (-1,[168, 579]), (-1,[568, 179]), (-1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,4,9,1) [6, 7] false (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C6.terms (by simpa [C6.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C7.terms (by
      have h := p.upper_area.1
      norm_num [C7.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [41, 31, 39, 34, 5], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 1, [59, 24, 52, 39, 9], ⟨357, true, (11961/100000)⟩⟩, ⟨.polynomial 2, [43, 25, 40, 31, 3], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 3, [27, 57, 20, 59, 25, 58, 13], ⟨568, true, (6461/62500)⟩⟩, ⟨.polynomial 4, [10], ⟨49, true, (310593/1000000)⟩⟩, ⟨.polynomial 5, [29, 6], ⟨146, true, (122023/1000000)⟩⟩, ⟨.polynomial 6, [59], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 7, [41], ⟨134, false, (721/1000)⟩⟩]
def state0 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨49, true, (310593/1000000)⟩, ⟨568, true, (6461/62500)⟩, ⟨137, true, (137151/1000000)⟩, ⟨357, true, (11961/100000)⟩, ⟨148, true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [19, 41, 60, 63, 16, 9], ⟨156, false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [19, 3, 59, 64, 68, 50], ⟨346, true, (93129/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [20, 4, 60, 65, 16, 10], ⟨169, false, (240727/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [20, 38, 57, 66, 68, 50, 46], ⟨368, true, (23433/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [20, 35, 61, 63, 66, 43, 11], ⟨478, true, (9591/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [20, 30, 58, 63, 69, 47, 44], ⟨456, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [21, 31, 59, 64, 9, 42, 39], ⟨469, true, (71423/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [19, 38, 12, 13, 18, 17], ⟨378, false, (119777/200000)⟩⟩]
def state1 : List Endpoint := [⟨378, false, (119777/200000)⟩, ⟨469, true, (71423/500000)⟩, ⟨456, true, (2171/15625)⟩, ⟨478, true, (9591/100000)⟩, ⟨368, true, (23433/200000)⟩, ⟨169, false, (240727/500000)⟩, ⟨346, true, (93129/1000000)⟩, ⟨156, false, (279829/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [18, 33, 4, 53, 56, 45, 3], ⟨467, true, (118461/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [1, 31, 5, 53, 10, 66, 65], ⟨16, true, (150767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 41, 47, 50, 77, 76, 11], ⟨37, true, (70923/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [20, 42, 48, 51, 30, 29], ⟨47, false, (621147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 43, 49, 52, 25, 12], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [22, 44, 50, 53, 47, 17, 38], ⟨678, true, (23669/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 35, 37, 40, 56, 8, 52], ⟨457, true, (137803/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [12, 36, 38, 41, 22, 49, 48], ⟨478, true, (96989/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (96989/1000000)⟩, ⟨457, true, (137803/1000000)⟩, ⟨678, true, (23669/250000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (70923/250000)⟩, ⟨16, true, (150767/1000000)⟩, ⟨467, true, (118461/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [13, 37, 39, 42, 46, 20, 43], ⟨578, true, (32733/250000)⟩⟩, ⟨.polynomial 8, [80, 77, 11], ⟨45, true, (20309/62500)⟩⟩, ⟨.polynomial 9, [81, 8, 20], ⟨14, true, (36579/100000)⟩⟩, ⟨.polynomial 10, [17, 63, 10], ⟨347, true, (30459/100000)⟩⟩, ⟨.polynomial 11, [64, 16, 6], ⟨378, true, (304841/1000000)⟩⟩, ⟨.polynomial 12, [6, 58, 52], ⟨145, true, (323803/1000000)⟩⟩, ⟨.polynomial 13, [53, 5, 46], ⟨158, true, (79233/250000)⟩⟩, ⟨.polynomial 14, [90, 62, 5, 70, 36], ⟨48, true, (93093/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (93093/1000000)⟩, ⟨158, true, (79233/250000)⟩, ⟨145, true, (323803/1000000)⟩, ⟨378, true, (304841/1000000)⟩, ⟨347, true, (30459/100000)⟩, ⟨14, true, (36579/100000)⟩, ⟨45, true, (20309/62500)⟩, ⟨578, true, (32733/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (93093/1000000)⟩, ⟨158, true, (79233/250000)⟩, ⟨145, true, (323803/1000000)⟩, ⟨378, true, (304841/1000000)⟩, ⟨347, true, (30459/100000)⟩, ⟨14, true, (36579/100000)⟩, ⟨45, true, (20309/62500)⟩, ⟨478, true, (96989/1000000)⟩, ⟨457, true, (137803/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (70923/250000)⟩, ⟨16, true, (150767/1000000)⟩, ⟨467, true, (118461/1000000)⟩, ⟨469, true, (71423/500000)⟩, ⟨368, true, (23433/200000)⟩, ⟨169, false, (240727/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 20, 21, 23, 24, 25, 26, 29, 33, 37, 38, 39, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 61, 62, 63, 68, 70, 71, 73, 74, 75, 76, 79, 83, 84, 85, 87, 89, 90, 91, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 15, [58, 13, 55, 4, 10], ⟨346, true, (46757/500000)⟩⟩, ⟨.polynomial 0, [48, 44, 47, 3, 24], ⟨148, true, (60447/500000)⟩⟩, ⟨.polynomial 16, [7, 39, 56, 43, 24], ⟨17, true, (52091/500000)⟩⟩, ⟨.polynomial 17, [58, 6, 43, 14, 3, 47, 12], ⟨68, true, (21821/200000)⟩⟩, ⟨.polynomial 18, [17, 40, 33, 6, 18, 41, 21], ⟨479, true, (97229/1000000)⟩⟩, ⟨.polynomial 19, [63, 38, 10, 49, 24, 18, 23], ⟨67, true, (62713/500000)⟩⟩, ⟨.polynomial 20, [54, 38, 8, 21, 51, 46, 24], ⟨568, true, (61647/500000)⟩⟩, ⟨.polynomial 21, [62, 1, 20], ⟨47, true, (336887/1000000)⟩⟩]
def state4 : List Endpoint := [⟨47, true, (336887/1000000)⟩, ⟨568, true, (61647/500000)⟩, ⟨67, true, (62713/500000)⟩, ⟨479, true, (97229/1000000)⟩, ⟨68, true, (21821/200000)⟩, ⟨17, true, (52091/500000)⟩, ⟨148, true, (60447/500000)⟩, ⟨346, true, (46757/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [60, 5, 45], ⟨15, true, (145091/500000)⟩⟩, ⟨.polynomial 23, [8, 53, 22], ⟨347, true, (12199/40000)⟩⟩, ⟨.polynomial 24, [51, 5, 40], ⟨149, true, (283229/1000000)⟩⟩, ⟨.polynomial 25, [0, 27], ⟨469, true, (149933/1000000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (145091/500000)⟩⟩, ⟨.polynomial 7, [15], ⟨134, false, (676197/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [24, 27, 8, 69, 72, 4], ⟨346, true, (23393/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [25, 28, 9, 70, 71, 61, 18], ⟨368, true, (124717/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (124717/1000000)⟩, ⟨346, true, (23393/250000)⟩, ⟨134, false, (676197/1000000)⟩, ⟨13, true, (145091/500000)⟩, ⟨469, true, (149933/1000000)⟩, ⟨149, true, (283229/1000000)⟩, ⟨347, true, (12199/40000)⟩, ⟨15, true, (145091/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [41, 48, 12, 28, 22, 18, 59], ⟨456, true, (155089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [42, 49, 13, 29, 9, 58, 24], ⟨467, true, (1549/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 0, 62, 3, 5, 23, 15], ⟨16, true, (185727/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 56, 60, 27, 77, 76, 6], ⟨37, true, (288531/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 57, 61, 28, 25, 11], ⟨17, true, (105989/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 58, 62, 29, 44, 7], ⟨347, false, (137671/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 59, 63, 30, 62, 15, 54], ⟨678, true, (48947/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [39, 52, 53, 56, 25, 6, 65], ⟨457, true, (18697/125000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (18697/125000)⟩, ⟨678, true, (48947/500000)⟩, ⟨347, false, (137671/250000)⟩, ⟨17, true, (105989/1000000)⟩, ⟨37, true, (288531/1000000)⟩, ⟨16, true, (185727/1000000)⟩, ⟨467, true, (1549/12500)⟩, ⟨456, true, (155089/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [40, 53, 54, 57, 22, 64, 63], ⟨478, true, (24597/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [41, 54, 55, 58, 26, 18, 59], ⟨578, true, (142107/1000000)⟩⟩, ⟨.polynomial 8, [81, 79, 9], ⟨45, true, (341089/1000000)⟩⟩, ⟨.polynomial 9, [82, 8, 47], ⟨14, true, (1603/4000)⟩⟩, ⟨.polynomial 26, [83, 22, 10], ⟨47, true, (171173/500000)⟩⟩, ⟨.polynomial 27, [84, 79, 17], ⟨49, true, (335933/1000000)⟩⟩, ⟨.polynomial 28, [82, 9, 67], ⟨15, true, (291989/1000000)⟩⟩, ⟨.polynomial 10, [16, 75, 13], ⟨347, true, (77623/250000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (77623/250000)⟩, ⟨15, true, (291989/1000000)⟩, ⟨49, true, (335933/1000000)⟩, ⟨47, true, (171173/500000)⟩, ⟨14, true, (1603/4000)⟩, ⟨45, true, (341089/1000000)⟩, ⟨578, true, (142107/1000000)⟩, ⟨478, true, (24597/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨347, true, (77623/250000)⟩, ⟨15, true, (291989/1000000)⟩, ⟨49, true, (335933/1000000)⟩, ⟨47, true, (171173/500000)⟩, ⟨14, true, (1603/4000)⟩, ⟨45, true, (341089/1000000)⟩, ⟨578, true, (142107/1000000)⟩, ⟨478, true, (24597/250000)⟩, ⟨457, true, (18697/125000)⟩, ⟨678, true, (48947/500000)⟩, ⟨347, false, (137671/250000)⟩, ⟨37, true, (288531/1000000)⟩, ⟨16, true, (185727/1000000)⟩, ⟨467, true, (1549/12500)⟩, ⟨456, true, (155089/1000000)⟩, ⟨368, true, (124717/1000000)⟩, ⟨134, false, (676197/1000000)⟩, ⟨13, true, (145091/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 42, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [45, 15, 9], ⟨378, true, (315611/1000000)⟩⟩, ⟨.polynomial 12, [9, 43, 39], ⟨145, true, (41947/125000)⟩⟩, ⟨.polynomial 13, [40, 8, 34], ⟨158, true, (328107/1000000)⟩⟩, ⟨.polynomial 15, [60, 16, 57, 3, 21], ⟨346, true, (48303/500000)⟩⟩, ⟨.polynomial 29, [61, 11, 7, 51, 14], ⟨48, true, (102699/1000000)⟩⟩, ⟨.polynomial 0, [53, 49, 52, 3, 29], ⟨148, true, (30699/250000)⟩⟩, ⟨.polynomial 16, [10, 44, 7, 48, 29], ⟨17, true, (111929/1000000)⟩⟩, ⟨.polynomial 17, [61, 6, 48, 18, 2, 52, 17], ⟨68, true, (119371/1000000)⟩⟩]
def state8 : List Endpoint := [⟨68, true, (119371/1000000)⟩, ⟨17, true, (111929/1000000)⟩, ⟨148, true, (30699/250000)⟩, ⟨48, true, (102699/1000000)⟩, ⟨346, true, (48303/500000)⟩, ⟨158, true, (328107/1000000)⟩, ⟨145, true, (41947/125000)⟩, ⟨378, true, (315611/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [65, 42, 12, 53, 25, 21, 24], ⟨67, true, (71423/500000)⟩⟩, ⟨.polynomial 20, [58, 42, 7, 24, 55, 50, 25], ⟨568, true, (137251/1000000)⟩⟩, ⟨.polynomial 30, [8, 40, 31, 46, 24, 41, 30], ⟨479, true, (25453/250000)⟩⟩, ⟨.polynomial 21, [65, 2, 24], ⟨47, true, (179883/500000)⟩⟩, ⟨.polynomial 22, [64, 5, 50], ⟨15, true, (297929/1000000)⟩⟩, ⟨.polynomial 23, [9, 58, 26], ⟨347, true, (156763/500000)⟩⟩, ⟨.polynomial 24, [56, 3, 45], ⟨149, true, (71953/250000)⟩⟩, ⟨.polynomial 31, [27, 40], ⟨69, true, (107041/1000000)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (107041/1000000)⟩, ⟨149, true, (71953/250000)⟩, ⟨347, true, (156763/500000)⟩, ⟨15, true, (297929/1000000)⟩, ⟨47, true, (179883/500000)⟩, ⟨479, true, (25453/250000)⟩, ⟨568, true, (137251/1000000)⟩, ⟨67, true, (71423/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [3], ⟨13, true, (297929/1000000)⟩⟩, ⟨.polynomial 7, [15], ⟨134, false, (83053/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [46, 39, 30, 72, 45, 41], ⟨156, false, (557657/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [37, 32, 10, 73, 76, 5], ⟨346, true, (4853/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [38, 33, 11, 74, 75, 67, 19], ⟨368, true, (126329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [48, 59, 14, 73, 16, 65, 15], ⟨478, true, (19713/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [48, 55, 14, 34, 27, 20, 66], ⟨456, true, (10131/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [49, 56, 15, 35, 11, 65, 1], ⟨467, true, (3183/25000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (3183/25000)⟩, ⟨456, true, (10131/62500)⟩, ⟨478, true, (19713/200000)⟩, ⟨368, true, (126329/1000000)⟩, ⟨346, true, (4853/50000)⟩, ⟨156, false, (557657/1000000)⟩, ⟨134, false, (83053/125000)⟩, ⟨13, true, (297929/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [50, 57, 16, 36, 26, 9, 64], ⟨469, true, (153887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [35, 1, 70, 5, 8, 29, 18], ⟨16, true, (203709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 64, 68, 34, 83, 82, 9], ⟨37, true, (145671/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [50, 65, 69, 35, 31, 14], ⟨17, true, (112889/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 66, 70, 36, 52, 10], ⟨347, false, (108543/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 67, 71, 37, 70, 19, 62], ⟨678, true, (100149/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [49, 60, 61, 64, 28, 7, 73], ⟨457, true, (38301/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [50, 61, 62, 65, 25, 72, 71], ⟨478, true, (19751/200000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (19751/200000)⟩, ⟨457, true, (38301/250000)⟩, ⟨678, true, (100149/1000000)⟩, ⟨347, false, (108543/200000)⟩, ⟨17, true, (112889/1000000)⟩, ⟨37, true, (145671/500000)⟩, ⟨16, true, (203709/1000000)⟩, ⟨469, true, (153887/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨478, true, (19751/200000)⟩, ⟨457, true, (38301/250000)⟩, ⟨678, true, (100149/1000000)⟩, ⟨347, false, (108543/200000)⟩, ⟨17, true, (112889/1000000)⟩, ⟨37, true, (145671/500000)⟩, ⟨16, true, (203709/1000000)⟩, ⟨469, true, (153887/1000000)⟩, ⟨467, true, (3183/25000)⟩, ⟨456, true, (10131/62500)⟩, ⟨368, true, (126329/1000000)⟩, ⟨346, true, (4853/50000)⟩, ⟨156, false, (557657/1000000)⟩, ⟨134, false, (83053/125000)⟩, ⟨13, true, (297929/1000000)⟩, ⟨69, true, (107041/1000000)⟩, ⟨568, true, (137251/1000000)⟩, ⟨67, true, (71423/500000)⟩, ⟨158, true, (328107/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 22, 23, 29, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [20, 30, 31, 34, 18, 16, 35], ⟨578, true, (73481/500000)⟩⟩, ⟨.polynomial 8, [55, 54, 10], ⟨45, true, (5439/15625)⟩⟩, ⟨.polynomial 9, [56, 8, 23], ⟨14, true, (104683/250000)⟩⟩, ⟨.polynomial 26, [57, 20, 11], ⟨47, true, (181583/500000)⟩⟩, ⟨.polynomial 27, [58, 19, 11], ⟨49, true, (44241/125000)⟩⟩, ⟨.polynomial 28, [57, 9, 43], ⟨15, true, (298889/1000000)⟩⟩, ⟨.polynomial 10, [17, 51, 14], ⟨347, true, (15869/50000)⟩⟩, ⟨.polynomial 11, [52, 17, 9], ⟨378, true, (159739/500000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (159739/500000)⟩, ⟨347, true, (15869/50000)⟩, ⟨15, true, (298889/1000000)⟩, ⟨49, true, (44241/125000)⟩, ⟨47, true, (181583/500000)⟩, ⟨14, true, (104683/250000)⟩, ⟨45, true, (5439/15625)⟩, ⟨578, true, (73481/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [9, 50, 46], ⟨145, true, (84801/250000)⟩⟩, ⟨.polynomial 13, [47, 8, 41], ⟨158, true, (166481/500000)⟩⟩, ⟨.polynomial 15, [67, 18, 64, 3, 29], ⟨346, true, (24753/250000)⟩⟩, ⟨.polynomial 29, [68, 11, 7, 58, 14], ⟨48, true, (21589/200000)⟩⟩, ⟨.polynomial 0, [60, 56, 59, 3, 36], ⟨148, true, (61691/500000)⟩⟩, ⟨.polynomial 16, [10, 51, 7, 55, 36], ⟨17, true, (2319/20000)⟩⟩, ⟨.polynomial 17, [68, 6, 55, 19, 2, 59, 17], ⟨68, true, (3849/31250)⟩⟩, ⟨.polynomial 19, [72, 49, 12, 60, 29, 23, 28], ⟨67, true, (9429/62500)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (9429/62500)⟩, ⟨68, true, (3849/31250)⟩, ⟨17, true, (2319/20000)⟩, ⟨148, true, (61691/500000)⟩, ⟨48, true, (21589/200000)⟩, ⟨346, true, (24753/250000)⟩, ⟨158, true, (166481/500000)⟩, ⟨145, true, (84801/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 20, [65, 49, 7, 26, 62, 57, 29], ⟨568, true, (141187/1000000)⟩⟩, ⟨.polynomial 30, [8, 47, 38, 53, 26, 48, 29], ⟨479, true, (103951/1000000)⟩⟩, ⟨.polynomial 21, [72, 2, 26], ⟨47, true, (23199/62500)⟩⟩, ⟨.polynomial 22, [71, 5, 57], ⟨15, true, (6039/20000)⟩⟩, ⟨.polynomial 23, [9, 65, 28], ⟨347, true, (79833/250000)⟩⟩, ⟨.polynomial 24, [63, 3, 52], ⟨149, true, (289951/1000000)⟩⟩, ⟨.polynomial 31, [28, 47], ⟨69, true, (23481/200000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (6039/20000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (6039/20000)⟩, ⟨69, true, (23481/200000)⟩, ⟨149, true, (289951/1000000)⟩, ⟨347, true, (79833/250000)⟩, ⟨15, true, (6039/20000)⟩, ⟨47, true, (23199/62500)⟩, ⟨479, true, (103951/1000000)⟩, ⟨568, true, (141187/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [15], ⟨134, false, (165199/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [53, 46, 31, 79, 52, 48], ⟨156, false, (555641/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [45, 34, 10, 80, 83, 5], ⟨346, true, (19861/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [46, 35, 11, 81, 82, 74, 19], ⟨368, true, (31727/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 66, 14, 80, 16, 72, 15], ⟨478, true, (99387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 62, 14, 35, 27, 20, 73], ⟨456, true, (82389/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [56, 63, 15, 36, 11, 72, 1], ⟨467, true, (25817/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [57, 64, 16, 37, 26, 9, 71], ⟨469, true, (78721/500000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (78721/500000)⟩, ⟨467, true, (25817/200000)⟩, ⟨456, true, (82389/500000)⟩, ⟨478, true, (99387/1000000)⟩, ⟨368, true, (31727/250000)⟩, ⟨346, true, (19861/200000)⟩, ⟨156, false, (555641/1000000)⟩, ⟨134, false, (165199/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨469, true, (78721/500000)⟩, ⟨467, true, (25817/200000)⟩, ⟨456, true, (82389/500000)⟩, ⟨478, true, (99387/1000000)⟩, ⟨368, true, (31727/250000)⟩, ⟨346, true, (19861/200000)⟩, ⟨156, false, (555641/1000000)⟩, ⟨134, false, (165199/250000)⟩, ⟨13, true, (6039/20000)⟩, ⟨69, true, (23481/200000)⟩, ⟨15, true, (6039/20000)⟩, ⟨568, true, (141187/1000000)⟩, ⟨67, true, (9429/62500)⟩, ⟨17, true, (2319/20000)⟩, ⟨158, true, (166481/500000)⟩, ⟨145, true, (84801/250000)⟩, ⟨14, true, (104683/250000)⟩, ⟨457, true, (38301/250000)⟩, ⟨347, false, (108543/200000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 16, 18, 22, 23, 29, 33, 35, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 1, 45, 5, 8, 16, 13], ⟨16, true, (8483/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 39, 43, 18, 58, 57, 9], ⟨37, true, (146353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [25, 40, 44, 19, 18, 12], ⟨17, true, (29111/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 41, 45, 20, 27, 10], ⟨347, false, (540259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [27, 42, 46, 21, 45, 15, 37], ⟨678, true, (20157/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [25, 35, 36, 39, 20, 7, 48], ⟨457, true, (77211/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [26, 36, 37, 40, 20, 17, 41], ⟨578, true, (7433/50000)⟩⟩, ⟨.polynomial 8, [61, 60, 9], ⟨45, true, (175389/500000)⟩⟩]
def state16 : List Endpoint := [⟨45, true, (175389/500000)⟩, ⟨578, true, (7433/50000)⟩, ⟨457, true, (77211/500000)⟩, ⟨678, true, (20157/200000)⟩, ⟨347, false, (540259/1000000)⟩, ⟨17, true, (29111/250000)⟩, ⟨37, true, (146353/500000)⟩, ⟨16, true, (8483/40000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [62, 7, 29], ⟨14, true, (213549/500000)⟩⟩, ⟨.polynomial 26, [63, 21, 10], ⟨47, true, (372949/1000000)⟩⟩, ⟨.polynomial 27, [64, 19, 10], ⟨49, true, (367847/1000000)⟩⟩, ⟨.polynomial 28, [63, 8, 49], ⟨15, true, (75611/250000)⟩⟩, ⟨.polynomial 10, [17, 57, 13], ⟨347, true, (32139/100000)⟩⟩, ⟨.polynomial 11, [58, 17, 8], ⟨378, true, (320693/1000000)⟩⟩, ⟨.polynomial 12, [8, 56, 52], ⟨145, true, (170211/500000)⟩⟩, ⟨.polynomial 13, [53, 8, 47], ⟨158, true, (16733/50000)⟩⟩]
def state17 : List Endpoint := [⟨158, true, (16733/50000)⟩, ⟨145, true, (170211/500000)⟩, ⟨378, true, (320693/1000000)⟩, ⟨347, true, (32139/100000)⟩, ⟨15, true, (75611/250000)⟩, ⟨49, true, (367847/1000000)⟩, ⟨47, true, (372949/1000000)⟩, ⟨14, true, (213549/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 15, [73, 17, 70, 3, 35], ⟨346, true, (100327/1000000)⟩⟩, ⟨.polynomial 29, [74, 20, 7, 64, 13], ⟨48, true, (110413/1000000)⟩⟩, ⟨.polynomial 0, [66, 62, 65, 3, 42], ⟨148, true, (123579/1000000)⟩⟩, ⟨.polynomial 16, [10, 57, 7, 61, 42], ⟨17, true, (29469/250000)⟩⟩, ⟨.polynomial 17, [74, 6, 61, 18, 2, 65, 16], ⟨68, true, (31149/250000)⟩⟩, ⟨.polynomial 19, [78, 55, 12, 66, 29, 22, 28], ⟨67, true, (154451/1000000)⟩⟩, ⟨.polynomial 20, [71, 55, 7, 26, 68, 63, 29], ⟨568, true, (142493/1000000)⟩⟩, ⟨.polynomial 30, [8, 53, 44, 59, 25, 54, 29], ⟨479, true, (5249/50000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (5249/50000)⟩, ⟨568, true, (142493/1000000)⟩, ⟨67, true, (154451/1000000)⟩, ⟨68, true, (31149/250000)⟩, ⟨17, true, (29469/250000)⟩, ⟨148, true, (123579/1000000)⟩, ⟨48, true, (110413/1000000)⟩, ⟨346, true, (100327/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [78, 2, 25], ⟨47, true, (47067/125000)⟩⟩, ⟨.polynomial 22, [77, 5, 63], ⟨15, true, (75969/250000)⟩⟩, ⟨.polynomial 23, [9, 71, 27], ⟨347, true, (80603/250000)⟩⟩, ⟨.polynomial 24, [69, 3, 58], ⟨149, true, (14549/50000)⟩⟩, ⟨.polynomial 31, [27, 53], ⟨69, true, (61113/500000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (75969/250000)⟩⟩, ⟨.polynomial 7, [15], ⟨134, false, (329789/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [59, 52, 30, 85, 58, 54], ⟨156, false, (554703/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, false, (554703/1000000)⟩, ⟨134, false, (329789/500000)⟩, ⟨13, true, (75969/250000)⟩, ⟨69, true, (61113/500000)⟩, ⟨149, true, (14549/50000)⟩, ⟨347, true, (80603/250000)⟩, ⟨15, true, (75969/250000)⟩, ⟨47, true, (47067/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [51, 33, 10, 86, 89, 5], ⟨346, true, (314/3125)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [52, 34, 11, 87, 88, 80, 19], ⟨368, true, (12709/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [61, 72, 14, 86, 16, 78, 15], ⟨478, true, (49881/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [61, 68, 14, 34, 27, 20, 79], ⟨456, true, (82889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [62, 69, 15, 35, 11, 78, 1], ⟨467, true, (129923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [63, 70, 16, 36, 26, 9, 77], ⟨469, true, (31941/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 1, 83, 5, 8, 29, 18], ⟨16, true, (43167/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 77, 81, 33, 96, 95, 9], ⟨37, true, (29333/100000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (29333/100000)⟩, ⟨16, true, (43167/200000)⟩, ⟨469, true, (31941/200000)⟩, ⟨467, true, (129923/1000000)⟩, ⟨456, true, (82889/500000)⟩, ⟨478, true, (49881/500000)⟩, ⟨368, true, (12709/100000)⟩, ⟨346, true, (314/3125)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨37, true, (29333/100000)⟩, ⟨16, true, (43167/200000)⟩, ⟨469, true, (31941/200000)⟩, ⟨467, true, (129923/1000000)⟩, ⟨456, true, (82889/500000)⟩, ⟨478, true, (49881/500000)⟩, ⟨368, true, (12709/100000)⟩, ⟨346, true, (314/3125)⟩, ⟨156, false, (554703/1000000)⟩, ⟨134, false, (329789/500000)⟩, ⟨13, true, (75969/250000)⟩, ⟨69, true, (61113/500000)⟩, ⟨15, true, (75969/250000)⟩, ⟨568, true, (142493/1000000)⟩, ⟨67, true, (154451/1000000)⟩, ⟨158, true, (16733/50000)⟩, ⟨145, true, (170211/500000)⟩, ⟨14, true, (213549/500000)⟩, ⟨457, true, (77211/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 24, 25, 31, 34, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [23, 38, 42, 18, 17, 12], ⟨17, true, (118107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 39, 43, 19, 25, 10], ⟨347, false, (107887/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [25, 40, 44, 20, 43, 15, 35], ⟨678, true, (25249/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [23, 33, 34, 37, 19, 7, 46], ⟨457, true, (154851/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [24, 34, 35, 38, 19, 17, 39], ⟨578, true, (3731/25000)⟩⟩, ⟨.polynomial 8, [59, 58, 9], ⟨45, true, (175889/500000)⟩⟩, ⟨.polynomial 9, [60, 7, 27], ⟨14, true, (215429/500000)⟩⟩, ⟨.polynomial 26, [61, 21, 10], ⟨47, true, (188687/500000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (188687/500000)⟩, ⟨14, true, (215429/500000)⟩, ⟨45, true, (175889/500000)⟩, ⟨578, true, (3731/25000)⟩, ⟨457, true, (154851/1000000)⟩, ⟨678, true, (25249/250000)⟩, ⟨347, false, (107887/200000)⟩, ⟨17, true, (118107/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [62, 19, 10], ⟨49, true, (374931/1000000)⟩⟩, ⟨.polynomial 28, [61, 8, 47], ⟨15, true, (304107/1000000)⟩⟩, ⟨.polynomial 10, [17, 55, 13], ⟨347, true, (323403/1000000)⟩⟩, ⟨.polynomial 11, [56, 17, 8], ⟨378, true, (160543/500000)⟩⟩, ⟨.polynomial 12, [8, 54, 50], ⟨145, true, (340851/1000000)⟩⟩, ⟨.polynomial 13, [51, 8, 45], ⟨158, true, (8381/25000)⟩⟩, ⟨.polynomial 15, [71, 17, 68, 3, 33], ⟨346, true, (100967/1000000)⟩⟩, ⟨.polynomial 29, [72, 20, 7, 62, 13], ⟨48, true, (697/6250)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (697/6250)⟩, ⟨346, true, (100967/1000000)⟩, ⟨158, true, (8381/25000)⟩, ⟨145, true, (340851/1000000)⟩, ⟨378, true, (160543/500000)⟩, ⟨347, true, (323403/1000000)⟩, ⟨15, true, (304107/1000000)⟩, ⟨49, true, (374931/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [64, 60, 63, 3, 40], ⟨148, true, (1932/15625)⟩⟩, ⟨.polynomial 16, [10, 55, 7, 59, 40], ⟨17, true, (3711/31250)⟩⟩, ⟨.polynomial 17, [72, 6, 59, 18, 2, 63, 16], ⟨68, true, (125153/1000000)⟩⟩, ⟨.polynomial 18, [22, 56, 49, 6, 21, 57, 27], ⟨479, true, (13213/125000)⟩⟩, ⟨.polynomial 19, [77, 54, 13, 65, 30, 23, 29], ⟨67, true, (156029/1000000)⟩⟩, ⟨.polynomial 20, [70, 54, 8, 27, 67, 62, 30], ⟨568, true, (142933/1000000)⟩⟩, ⟨.polynomial 21, [76, 1, 25], ⟨47, true, (47369/125000)⟩⟩, ⟨.polynomial 22, [75, 5, 61], ⟨15, true, (19047/62500)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (19047/62500)⟩, ⟨47, true, (47369/125000)⟩, ⟨568, true, (142933/1000000)⟩, ⟨67, true, (156029/1000000)⟩, ⟨479, true, (13213/125000)⟩, ⟨68, true, (125153/1000000)⟩, ⟨17, true, (3711/31250)⟩, ⟨148, true, (1932/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [9, 69, 27], ⟨347, true, (32389/100000)⟩⟩, ⟨.polynomial 24, [67, 5, 56], ⟨149, true, (36463/125000)⟩⟩, ⟨.polynomial 31, [27, 51], ⟨69, true, (124393/1000000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (19047/62500)⟩⟩, ⟨.polynomial 7, [15], ⟨134, false, (659149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [57, 50, 30, 83, 56, 52], ⟨156, false, (277141/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [49, 33, 9, 84, 87, 5], ⟨346, true, (1263/12500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [50, 34, 10, 85, 86, 78, 19], ⟨368, true, (127149/1000000)⟩⟩]
def state24 : List Endpoint := [⟨368, true, (127149/1000000)⟩, ⟨346, true, (1263/12500)⟩, ⟨156, false, (277141/500000)⟩, ⟨134, false, (659149/1000000)⟩, ⟨13, true, (19047/62500)⟩, ⟨69, true, (124393/1000000)⟩, ⟨149, true, (36463/125000)⟩, ⟨347, true, (32389/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [59, 70, 14, 84, 16, 76, 15], ⟨478, true, (12491/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [59, 66, 14, 34, 27, 20, 77], ⟨456, true, (41539/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [60, 67, 15, 35, 11, 76, 1], ⟨467, true, (130303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [61, 68, 16, 36, 26, 9, 75], ⟨469, true, (160847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 1, 81, 5, 8, 29, 18], ⟨16, true, (217489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 75, 79, 33, 94, 93, 9], ⟨37, true, (58721/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [61, 76, 80, 34, 31, 14], ⟨17, true, (14857/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [62, 77, 81, 35, 63, 10], ⟨347, false, (107829/200000)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (107829/200000)⟩, ⟨17, true, (14857/125000)⟩, ⟨37, true, (58721/200000)⟩, ⟨16, true, (217489/1000000)⟩, ⟨469, true, (160847/1000000)⟩, ⟨467, true, (130303/1000000)⟩, ⟨456, true, (41539/250000)⟩, ⟨478, true, (12491/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, false, (107829/200000)⟩, ⟨17, true, (14857/125000)⟩, ⟨37, true, (58721/200000)⟩, ⟨16, true, (217489/1000000)⟩, ⟨469, true, (160847/1000000)⟩, ⟨467, true, (130303/1000000)⟩, ⟨456, true, (41539/250000)⟩, ⟨478, true, (12491/125000)⟩, ⟨368, true, (127149/1000000)⟩, ⟨346, true, (1263/12500)⟩, ⟨156, false, (277141/500000)⟩, ⟨134, false, (659149/1000000)⟩, ⟨13, true, (19047/62500)⟩, ⟨69, true, (124393/1000000)⟩, ⟨568, true, (142933/1000000)⟩, ⟨67, true, (156029/1000000)⟩, ⟨158, true, (8381/25000)⟩, ⟨145, true, (340851/1000000)⟩, ⟨457, true, (154851/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 26, 27, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [23, 38, 42, 18, 41, 14, 33], ⟨678, true, (101067/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [21, 31, 32, 35, 18, 7, 44], ⟨457, true, (155007/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [22, 32, 33, 36, 18, 16, 37], ⟨578, true, (149437/1000000)⟩⟩, ⟨.polynomial 8, [57, 56, 9], ⟨45, true, (88039/250000)⟩⟩, ⟨.polynomial 9, [58, 7, 25], ⟨14, true, (6758/15625)⟩⟩, ⟨.polynomial 26, [59, 20, 10], ⟨47, true, (94833/250000)⟩⟩, ⟨.polynomial 27, [60, 19, 10], ⟨49, true, (1182/3125)⟩⟩, ⟨.polynomial 28, [59, 8, 45], ⟨15, true, (38107/125000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (38107/125000)⟩, ⟨49, true, (1182/3125)⟩, ⟨47, true, (94833/250000)⟩, ⟨14, true, (6758/15625)⟩, ⟨45, true, (88039/250000)⟩, ⟨578, true, (149437/1000000)⟩, ⟨457, true, (155007/1000000)⟩, ⟨678, true, (101067/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 10, [17, 53, 13], ⟨347, true, (324343/1000000)⟩⟩, ⟨.polynomial 11, [54, 17, 8], ⟨378, true, (5019/15625)⟩⟩, ⟨.polynomial 12, [8, 52, 48], ⟨145, true, (341007/1000000)⟩⟩, ⟨.polynomial 13, [49, 8, 43], ⟨158, true, (335437/1000000)⟩⟩, ⟨.polynomial 15, [69, 17, 66, 3, 31], ⟨346, true, (101261/1000000)⟩⟩, ⟨.polynomial 29, [70, 20, 7, 60, 13], ⟨48, true, (22399/200000)⟩⟩, ⟨.polynomial 0, [62, 58, 61, 3, 38], ⟨148, true, (61837/500000)⟩⟩, ⟨.polynomial 16, [10, 53, 7, 57, 38], ⟨17, true, (5957/50000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (5957/50000)⟩, ⟨148, true, (61837/500000)⟩, ⟨48, true, (22399/200000)⟩, ⟨346, true, (101261/1000000)⟩, ⟨158, true, (335437/1000000)⟩, ⟨145, true, (341007/1000000)⟩, ⟨378, true, (5019/15625)⟩, ⟨347, true, (324343/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [70, 6, 57, 18, 2, 61, 16], ⟨68, true, (31343/250000)⟩⟩, ⟨.polynomial 18, [22, 54, 47, 6, 21, 55, 27], ⟨479, true, (53033/500000)⟩⟩, ⟨.polynomial 19, [75, 52, 13, 63, 30, 23, 29], ⟨67, true, (19589/125000)⟩⟩, ⟨.polynomial 20, [68, 52, 8, 27, 65, 60, 30], ⟨568, true, (71543/500000)⟩⟩, ⟨.polynomial 21, [74, 1, 25], ⟨47, true, (76003/200000)⟩⟩, ⟨.polynomial 22, [73, 5, 59], ⟨15, true, (15257/50000)⟩⟩, ⟨.polynomial 23, [9, 67, 27], ⟨347, true, (81141/250000)⟩⟩, ⟨.polynomial 24, [65, 5, 54], ⟨149, true, (146033/500000)⟩⟩]
def state28 : List Endpoint := [⟨149, true, (146033/500000)⟩, ⟨347, true, (81141/250000)⟩, ⟨15, true, (15257/50000)⟩, ⟨47, true, (76003/200000)⟩, ⟨568, true, (71543/500000)⟩, ⟨67, true, (19589/125000)⟩, ⟨479, true, (53033/500000)⟩, ⟨68, true, (31343/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [27, 49], ⟨69, true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (15257/50000)⟩⟩, ⟨.polynomial 7, [15], ⟨134, false, (658993/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [55, 48, 30, 81, 54, 50], ⟨156, false, (34631/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [47, 33, 9, 82, 85, 5], ⟨346, true, (50647/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [48, 34, 10, 83, 84, 76, 19], ⟨368, true, (127169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 68, 14, 82, 16, 74, 15], ⟨478, true, (49999/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [57, 64, 14, 34, 27, 20, 75], ⟨456, true, (1663/10000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (1663/10000)⟩, ⟨478, true, (49999/500000)⟩, ⟨368, true, (127169/1000000)⟩, ⟨346, true, (50647/500000)⟩, ⟨156, false, (34631/62500)⟩, ⟨134, false, (658993/1000000)⟩, ⟨13, true, (15257/50000)⟩, ⟨69, true, (125347/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [58, 65, 15, 35, 11, 74, 1], ⟨467, true, (130469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [59, 66, 16, 36, 26, 9, 73], ⟨469, true, (161373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 1, 79, 5, 8, 29, 18], ⟨16, true, (43641/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 73, 77, 33, 92, 91, 9], ⟨37, true, (73431/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [59, 74, 78, 34, 31, 14], ⟨17, true, (59593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [60, 75, 79, 35, 61, 10], ⟨347, false, (539039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 76, 80, 36, 79, 18, 71], ⟨678, true, (25273/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [59, 69, 70, 73, 28, 7, 82], ⟨457, true, (31013/200000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (31013/200000)⟩, ⟨678, true, (25273/250000)⟩, ⟨347, false, (539039/1000000)⟩, ⟨17, true, (59593/500000)⟩, ⟨37, true, (73431/250000)⟩, ⟨16, true, (43641/200000)⟩, ⟨469, true, (161373/1000000)⟩, ⟨467, true, (130469/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨457, true, (31013/200000)⟩, ⟨678, true, (25273/250000)⟩, ⟨347, false, (539039/1000000)⟩, ⟨17, true, (59593/500000)⟩, ⟨37, true, (73431/250000)⟩, ⟨16, true, (43641/200000)⟩, ⟨469, true, (161373/1000000)⟩, ⟨467, true, (130469/1000000)⟩, ⟨456, true, (1663/10000)⟩, ⟨478, true, (49999/500000)⟩, ⟨368, true, (127169/1000000)⟩, ⟨346, true, (50647/500000)⟩, ⟨156, false, (34631/62500)⟩, ⟨134, false, (658993/1000000)⟩, ⟨13, true, (15257/50000)⟩, ⟨69, true, (125347/1000000)⟩, ⟨568, true, (71543/500000)⟩, ⟨67, true, (19589/125000)⟩, ⟨158, true, (335437/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 28, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [20, 30, 31, 34, 18, 16, 35], ⟨578, true, (29901/200000)⟩⟩, ⟨.polynomial 8, [55, 54, 9], ⟨45, true, (3523/10000)⟩⟩, ⟨.polynomial 9, [56, 7, 23], ⟨14, true, (108307/250000)⟩⟩, ⟨.polynomial 26, [57, 20, 10], ⟨47, true, (380181/1000000)⟩⟩, ⟨.polynomial 27, [58, 19, 10], ⟨49, true, (9493/25000)⟩⟩, ⟨.polynomial 28, [57, 8, 43], ⟨15, true, (152593/500000)⟩⟩, ⟨.polynomial 10, [17, 51, 13], ⟨347, true, (324763/1000000)⟩⟩, ⟨.polynomial 11, [52, 17, 8], ⟨378, true, (321261/1000000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (321261/1000000)⟩, ⟨347, true, (324763/1000000)⟩, ⟨15, true, (152593/500000)⟩, ⟨49, true, (9493/25000)⟩, ⟨47, true, (380181/1000000)⟩, ⟨14, true, (108307/250000)⟩, ⟨45, true, (3523/10000)⟩, ⟨578, true, (29901/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [8, 50, 46], ⟨145, true, (68213/200000)⟩⟩, ⟨.polynomial 13, [47, 8, 41], ⟨158, true, (67101/200000)⟩⟩, ⟨.polynomial 15, [67, 17, 64, 3, 29], ⟨346, true, (101391/1000000)⟩⟩, ⟨.polynomial 29, [68, 20, 7, 58, 13], ⟨48, true, (28049/250000)⟩⟩, ⟨.polynomial 0, [60, 56, 59, 3, 36], ⟨148, true, (123683/1000000)⟩⟩, ⟨.polynomial 16, [10, 51, 7, 55, 36], ⟨17, true, (119309/1000000)⟩⟩, ⟨.polynomial 17, [68, 6, 55, 18, 2, 59, 16], ⟨68, true, (6273/50000)⟩⟩, ⟨.polynomial 18, [22, 52, 45, 6, 21, 53, 27], ⟨479, true, (106227/1000000)⟩⟩]
def state32 : List Endpoint := [⟨479, true, (106227/1000000)⟩, ⟨68, true, (6273/50000)⟩, ⟨17, true, (119309/1000000)⟩, ⟨148, true, (123683/1000000)⟩, ⟨48, true, (28049/250000)⟩, ⟨346, true, (101391/1000000)⟩, ⟨158, true, (67101/200000)⟩, ⟨145, true, (68213/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 19, [73, 50, 13, 61, 30, 23, 29], ⟨67, true, (39251/250000)⟩⟩, ⟨.polynomial 20, [66, 50, 8, 27, 63, 58, 30], ⟨568, true, (71571/500000)⟩⟩, ⟨.polynomial 21, [72, 1, 25], ⟨47, true, (380473/1000000)⟩⟩, ⟨.polynomial 22, [71, 5, 57], ⟨15, true, (305309/1000000)⟩⟩, ⟨.polynomial 23, [9, 65, 27], ⟨347, true, (16243/50000)⟩⟩, ⟨.polynomial 24, [63, 5, 52], ⟨149, true, (292227/1000000)⟩⟩, ⟨.polynomial 31, [27, 47], ⟨69, true, (125759/1000000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (305309/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (305309/1000000)⟩, ⟨69, true, (125759/1000000)⟩, ⟨149, true, (292227/1000000)⟩, ⟨347, true, (16243/50000)⟩, ⟨15, true, (305309/1000000)⟩, ⟨47, true, (380473/1000000)⟩, ⟨568, true, (71571/500000)⟩, ⟨67, true, (39251/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 7, [15], ⟨134, false, (131787/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [53, 46, 30, 79, 52, 48], ⟨156, false, (17313/31250)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [45, 33, 9, 80, 83, 5], ⟨346, true, (50703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [46, 34, 10, 81, 82, 74, 19], ⟨368, true, (5087/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 66, 14, 80, 16, 72, 15], ⟨478, true, (25007/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 62, 14, 34, 27, 20, 73], ⟨456, true, (166357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [56, 63, 15, 35, 11, 72, 1], ⟨467, true, (130541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [57, 64, 16, 36, 26, 9, 71], ⟨469, true, (80803/500000)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (80803/500000)⟩, ⟨467, true, (130541/1000000)⟩, ⟨456, true, (166357/1000000)⟩, ⟨478, true, (25007/250000)⟩, ⟨368, true, (5087/40000)⟩, ⟨346, true, (50703/500000)⟩, ⟨156, false, (17313/31250)⟩, ⟨134, false, (131787/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨469, true, (80803/500000)⟩, ⟨467, true, (130541/1000000)⟩, ⟨456, true, (166357/1000000)⟩, ⟨478, true, (25007/250000)⟩, ⟨368, true, (5087/40000)⟩, ⟨346, true, (50703/500000)⟩, ⟨156, false, (17313/31250)⟩, ⟨134, false, (131787/200000)⟩, ⟨13, true, (305309/1000000)⟩, ⟨69, true, (125759/1000000)⟩, ⟨15, true, (305309/1000000)⟩, ⟨568, true, (71571/500000)⟩, ⟨67, true, (39251/250000)⟩, ⟨17, true, (119309/1000000)⟩, ⟨158, true, (67101/200000)⟩, ⟨145, true, (68213/200000)⟩, ⟨14, true, (108307/250000)⟩, ⟨457, true, (31013/200000)⟩, ⟨347, false, (539039/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 18, 22, 23, 29, 32, 34, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 1, 45, 5, 8, 16, 13], ⟨16, true, (218513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 39, 43, 18, 58, 57, 9], ⟨37, true, (11751/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [25, 40, 44, 19, 18, 12], ⟨17, true, (119329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 41, 45, 20, 27, 10], ⟨347, false, (539/1000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [27, 42, 46, 21, 45, 15, 37], ⟨678, true, (101101/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [25, 35, 36, 39, 20, 7, 48], ⟨457, true, (155087/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [26, 36, 37, 40, 20, 17, 41], ⟨578, true, (149529/1000000)⟩⟩, ⟨.polynomial 8, [61, 60, 9], ⟨45, true, (352357/1000000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (352357/1000000)⟩, ⟨578, true, (149529/1000000)⟩, ⟨457, true, (155087/1000000)⟩, ⟨678, true, (101101/1000000)⟩, ⟨347, false, (539/1000)⟩, ⟨17, true, (119329/1000000)⟩, ⟨37, true, (11751/40000)⟩, ⟨16, true, (218513/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 9, [62, 7, 29], ⟨14, true, (6774/15625)⟩⟩, ⟨.polynomial 26, [63, 21, 10], ⟨47, true, (76109/200000)⟩⟩, ⟨.polynomial 27, [64, 19, 10], ⟨49, true, (76073/200000)⟩⟩, ⟨.polynomial 28, [63, 8, 49], ⟨15, true, (305329/1000000)⟩⟩, ⟨.polynomial 10, [17, 57, 13], ⟨347, true, (324947/1000000)⟩⟩, ⟨.polynomial 11, [58, 17, 8], ⟨378, true, (80319/250000)⟩⟩, ⟨.polynomial 12, [8, 56, 52], ⟨145, true, (341087/1000000)⟩⟩, ⟨.polynomial 13, [53, 8, 47], ⟨158, true, (335529/1000000)⟩⟩]
def state36 : List Endpoint := [⟨158, true, (335529/1000000)⟩, ⟨145, true, (341087/1000000)⟩, ⟨378, true, (80319/250000)⟩, ⟨347, true, (324947/1000000)⟩, ⟨15, true, (305329/1000000)⟩, ⟨49, true, (76073/200000)⟩, ⟨47, true, (76109/200000)⟩, ⟨14, true, (6774/15625)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [73, 17, 70, 3, 35], ⟨346, true, (12681/125000)⟩⟩, ⟨.polynomial 29, [74, 20, 7, 64, 13], ⟨48, true, (112281/1000000)⟩⟩, ⟨.polynomial 0, [66, 62, 65, 3, 42], ⟨148, true, (61843/500000)⟩⟩, ⟨.polynomial 16, [10, 57, 7, 61, 42], ⟨17, true, (59691/500000)⟩⟩, ⟨.polynomial 32, [54, 77, 65, 11, 42, 74, 39], ⟨136, true, (61529/500000)⟩⟩, ⟨.polynomial 17, [75, 7, 62, 19, 3, 66, 17], ⟨68, true, (25099/200000)⟩⟩, ⟨.polynomial 18, [23, 59, 52, 7, 22, 60, 28], ⟨479, true, (106297/1000000)⟩⟩, ⟨.polynomial 19, [80, 57, 14, 68, 31, 24, 30], ⟨67, true, (19641/125000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (19641/125000)⟩, ⟨479, true, (106297/1000000)⟩, ⟨68, true, (25099/200000)⟩, ⟨136, true, (61529/500000)⟩, ⟨17, true, (59691/500000)⟩, ⟨148, true, (61843/500000)⟩, ⟨48, true, (112281/1000000)⟩, ⟨346, true, (12681/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [73, 57, 9, 28, 70, 65, 31], ⟨568, true, (71581/500000)⟩⟩, ⟨.polynomial 21, [79, 1, 26], ⟨47, true, (380669/1000000)⟩⟩, ⟨.polynomial 22, [78, 6, 64], ⟨15, true, (152691/500000)⟩⟩, ⟨.polynomial 23, [10, 72, 28], ⟨347, true, (324989/1000000)⟩⟩, ⟨.polynomial 24, [70, 5, 59], ⟨149, true, (292297/1000000)⟩⟩, ⟨.polynomial 31, [28, 54], ⟨69, true, (125937/1000000)⟩⟩, ⟨.polynomial 6, [3], ⟨13, true, (152691/500000)⟩⟩, ⟨.polynomial 7, [16], ⟨134, false, (658913/1000000)⟩⟩]
def state38 : List Endpoint := [⟨134, false, (658913/1000000)⟩, ⟨13, true, (152691/500000)⟩, ⟨69, true, (125937/1000000)⟩, ⟨149, true, (292297/1000000)⟩, ⟨347, true, (324989/1000000)⟩, ⟨15, true, (152691/500000)⟩, ⟨47, true, (380669/1000000)⟩, ⟨568, true, (71581/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [60, 53, 31, 86, 59, 55], ⟨156, false, (553981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [52, 34, 9, 87, 90, 5], ⟨346, true, (50727/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [53, 35, 10, 88, 89, 81, 20], ⟨368, true, (63589/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 73, 15, 87, 17, 79, 16], ⟨478, true, (2501/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [62, 69, 14, 35, 28, 21, 80], ⟨456, true, (166379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [63, 70, 15, 36, 11, 79, 1], ⟨467, true, (32643/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [64, 71, 16, 37, 27, 9, 78], ⟨469, true, (161707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [35, 1, 84, 5, 8, 30, 19], ⟨16, true, (54661/250000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (54661/250000)⟩, ⟨469, true, (161707/1000000)⟩, ⟨467, true, (32643/250000)⟩, ⟨456, true, (166379/1000000)⟩, ⟨478, true, (2501/25000)⟩, ⟨368, true, (63589/500000)⟩, ⟨346, true, (50727/500000)⟩, ⟨156, false, (553981/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨16, true, (54661/250000)⟩, ⟨469, true, (161707/1000000)⟩, ⟨467, true, (32643/250000)⟩, ⟨456, true, (166379/1000000)⟩, ⟨478, true, (2501/25000)⟩, ⟨368, true, (63589/500000)⟩, ⟨346, true, (50727/500000)⟩, ⟨156, false, (553981/1000000)⟩, ⟨134, false, (658913/1000000)⟩, ⟨13, true, (152691/500000)⟩, ⟨69, true, (125937/1000000)⟩, ⟨15, true, (152691/500000)⟩, ⟨568, true, (71581/500000)⟩, ⟨67, true, (19641/125000)⟩, ⟨136, true, (61529/500000)⟩, ⟨158, true, (335529/1000000)⟩, ⟨145, true, (341087/1000000)⟩, ⟨14, true, (6774/15625)⟩, ⟨457, true, (155087/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨169, false, (240727/500000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 19, 24, 25, 31, 34, 59, 60, 61, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 35, 38, 18, 51, 50, 9], ⟨37, true, (293797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [23, 36, 39, 19, 18, 12], ⟨17, true, (119391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 37, 40, 20, 25, 10], ⟨347, false, (107797/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [25, 38, 41, 21, 40, 15, 33], ⟨678, true, (6319/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [24, 31, 32, 35, 20, 7, 43], ⟨457, true, (31019/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [25, 32, 33, 36, 20, 17, 37], ⟨578, true, (149537/1000000)⟩⟩, ⟨.polynomial 9, [55, 6, 27], ⟨14, true, (433667/1000000)⟩⟩, ⟨.polynomial 26, [56, 20, 9], ⟨47, true, (3807/10000)⟩⟩]
def state40 : List Endpoint := [⟨47, true, (3807/10000)⟩, ⟨14, true, (433667/1000000)⟩, ⟨578, true, (149537/1000000)⟩, ⟨457, true, (31019/200000)⟩, ⟨678, true, (6319/62500)⟩, ⟨347, false, (107797/200000)⟩, ⟨17, true, (119391/1000000)⟩, ⟨37, true, (293797/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [57, 18, 9], ⟨49, true, (95161/250000)⟩⟩, ⟨.polynomial 28, [57, 7, 44], ⟨15, true, (305391/1000000)⟩⟩, ⟨.polynomial 10, [16, 51, 12], ⟨347, true, (162513/500000)⟩⟩, ⟨.polynomial 33, [25, 16, 41], ⟨138, true, (85809/250000)⟩⟩, ⟨.polynomial 11, [53, 17, 8], ⟨378, true, (160641/500000)⟩⟩, ⟨.polynomial 12, [8, 51, 48], ⟨145, true, (68219/200000)⟩⟩, ⟨.polynomial 13, [49, 8, 43], ⟨158, true, (335537/1000000)⟩⟩, ⟨.polynomial 34, [68, 3, 24, 61, 41], ⟨123, true, (131/1250)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (131/1250)⟩, ⟨158, true, (335537/1000000)⟩, ⟨145, true, (68219/200000)⟩, ⟨378, true, (160641/500000)⟩, ⟨138, true, (85809/250000)⟩, ⟨347, true, (162513/500000)⟩, ⟨15, true, (305391/1000000)⟩, ⟨49, true, (95161/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 35, [69, 3, 15, 62, 42], ⟨237, true, (99381/1000000)⟩⟩, ⟨.polynomial 15, [68, 19, 66, 6, 36], ⟨346, true, (3171/31250)⟩⟩, ⟨.polynomial 29, [69, 22, 10, 61, 15], ⟨48, true, (28079/250000)⟩⟩, ⟨.polynomial 0, [63, 59, 62, 5, 42], ⟨148, true, (15461/125000)⟩⟩, ⟨.polynomial 16, [13, 55, 10, 58, 42], ⟨17, true, (119413/1000000)⟩⟩, ⟨.polynomial 17, [70, 8, 58, 20, 2, 62, 18], ⟨68, true, (125509/1000000)⟩⟩, ⟨.polynomial 18, [24, 56, 49, 8, 23, 57, 29], ⟨479, true, (13291/125000)⟩⟩, ⟨.polynomial 19, [74, 54, 16, 64, 32, 25, 31], ⟨67, true, (157181/1000000)⟩⟩]
def state42 : List Endpoint := [⟨67, true, (157181/1000000)⟩, ⟨479, true, (13291/125000)⟩, ⟨68, true, (125509/1000000)⟩, ⟨17, true, (119413/1000000)⟩, ⟨148, true, (15461/125000)⟩, ⟨48, true, (28079/250000)⟩, ⟨346, true, (3171/31250)⟩, ⟨237, true, (99381/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [69, 54, 10, 29, 66, 61, 32], ⟨568, true, (14317/100000)⟩⟩, ⟨.polynomial 36, [55, 58, 0, 53, 10, 52, 32], ⟨789, true, (3839/40000)⟩⟩, ⟨.polynomial 21, [75, 2, 28], ⟨47, true, (380753/1000000)⟩⟩, ⟨.polynomial 22, [75, 6, 62], ⟨15, true, (305413/1000000)⟩⟩, ⟨.polynomial 37, [28, 6, 58], ⟨18, true, (437153/1000000)⟩⟩, ⟨.polynomial 23, [11, 70, 31], ⟨347, true, (81261/250000)⟩⟩, ⟨.polynomial 24, [68, 7, 58], ⟨149, true, (36541/125000)⟩⟩, ⟨.polynomial 38, [60, 59, 5], ⟨189, true, (11279/40000)⟩⟩]
def state43 : List Endpoint := [⟨189, true, (11279/40000)⟩, ⟨149, true, (36541/125000)⟩, ⟨347, true, (81261/250000)⟩, ⟨18, true, (437153/1000000)⟩, ⟨15, true, (305413/1000000)⟩, ⟨47, true, (380753/1000000)⟩, ⟨789, true, (3839/40000)⟩, ⟨568, true, (14317/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨189, true, (11279/40000)⟩, ⟨149, true, (36541/125000)⟩, ⟨347, true, (81261/250000)⟩, ⟨18, true, (437153/1000000)⟩, ⟨15, true, (305413/1000000)⟩, ⟨47, true, (380753/1000000)⟩, ⟨67, true, (157181/1000000)⟩, ⟨68, true, (125509/1000000)⟩, ⟨17, true, (119413/1000000)⟩, ⟨148, true, (15461/125000)⟩, ⟨48, true, (28079/250000)⟩, ⟨237, true, (99381/1000000)⟩, ⟨123, true, (131/1250)⟩, ⟨145, true, (68219/200000)⟩, ⟨49, true, (95161/250000)⟩, ⟨14, true, (433667/1000000)⟩, ⟨457, true, (31019/200000)⟩, ⟨347, false, (107797/200000)⟩, ⟨16, true, (54661/250000)⟩, ⟨467, true, (32643/250000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 15, 16, 18, 23, 25, 27, 29, 32, 34, 51, 53, 54, 56, 57, 62, 65, 66, 67, 68, 70, 72, 73, 75, 78, 79, 80, 81, 83, 84, 85] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 6, [4], ⟨13, true, (305413/1000000)⟩⟩, ⟨.polynomial 7, [14], ⟨134, false, (131781/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [22, 21, 8, 39, 40, 4], ⟨346, true, (4059/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [27, 31, 11, 39, 13, 34, 12], ⟨478, true, (50023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [27, 29, 11, 22, 44, 16, 38], ⟨236, true, (47483/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [28, 30, 12, 23, 10, 35, 1], ⟨467, true, (26117/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [23, 0, 38, 3, 5, 21, 14], ⟨16, true, (2187/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [29, 35, 37, 23, 22, 11], ⟨17, true, (119417/1000000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (119417/1000000)⟩, ⟨16, true, (2187/10000)⟩, ⟨467, true, (26117/200000)⟩, ⟨236, true, (47483/500000)⟩, ⟨478, true, (50023/500000)⟩, ⟨346, true, (4059/40000)⟩, ⟨134, false, (131781/200000)⟩, ⟨13, true, (305413/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305413/1000000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-437153/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-95161/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((131781/200000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-11279/40000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-36541/125000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-47483/500000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-2187/10000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-99381/1000000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-119417/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-81261/250000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-122023/1000000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-380753/1000000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,9,1,6) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[3, 6]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (305413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((305413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (437153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((437153/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (95161/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((95161/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (131781/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((131781/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (11279/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((11279/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (36541/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((36541/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (47483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((47483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (2187/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((2187/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (99381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((99381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (119417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((119417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (81261/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((81261/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (122023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((122023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (380753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((380753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126117/1000000),(219671/500000)), ((123937/1000000),(124971/250000)), ((106339/200000),(849989/1000000)), ((212313/500000),(371913/500000)), ((106339/200000),(849989/1000000)), ((56327/100000),(873809/1000000)), ((117/400),(220/251)), ((30637/100000),(685631/1000000)), ((79857/500000),(630173/1000000)), ((35403/62500),(873809/1000000)), ((146771/200000),1), ((126191/1000000),(137103/250000)), ((123937/1000000),(31657/55000)), ((775677/1000000),1)]

def box0 : Box := [((31/251),(219671/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(158429/200000)), ((23343/55000),(220/251)), ((280329/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((270657/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(264023/500000)⟩, ⟨0,5,true,(235977/500000)⟩, ⟨1,0,false,(219671/500000)⟩, ⟨1,5,true,(280329/500000)⟩, ⟨1,10,true,(580557/1000000)⟩, ⟨2,13,true,(270657/500000)⟩, ⟨3,10,true,(611627/1000000)⟩, ⟨4,3,false,(158429/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(219671/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(158429/200000)), ((23343/55000),(220/251)), ((280329/500000),(220/251)), ((145221/500000),(220/251)), ((63059/500000),(405301/500000)), ((15859/100000),(847233/1000000)), ((65991/500000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((96821/125000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(73877/125000)⟩, ⟨6,13,true,(96821/125000)⟩, ⟨7,7,true,(63059/500000)⟩, ⟨8,6,true,(145221/500000)⟩, ⟨9,7,false,(405301/500000)⟩, ⟨10,9,true,(65991/500000)⟩, ⟨11,8,true,(15859/100000)⟩, ⟨12,8,false,(847233/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(219671/500000)), ((31/251),(53039/100000)), ((23343/55000),(220/251)), ((23343/55000),(158429/200000)), ((529671/1000000),(220/251)), ((280329/500000),(220/251)), ((145221/500000),(220/251)), ((303903/1000000),(696097/1000000)), ((15859/100000),(161721/250000)), ((27599/50000),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((96821/125000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(729973/1000000)⟩, ⟨14,9,true,(538231/1000000)⟩, ⟨15,8,false,(161721/250000)⟩, ⟨16,7,true,(303903/1000000)⟩, ⟨17,9,true,(27599/50000)⟩, ⟨18,7,false,(696097/1000000)⟩, ⟨19,1,false,(53039/100000)⟩, ⟨20,4,true,(529671/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(219671/500000)), ((31/251),(250719/500000)), ((529671/1000000),(53807/62500)), ((23343/55000),(149229/200000)), ((529671/1000000),(53807/62500)), ((280329/500000),(220/251)), ((145221/500000),(220/251)), ((303903/1000000),(696097/1000000)), ((15859/100000),(161721/250000)), ((282763/500000),(220/251)), ((180101/250000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((96821/125000),1)]
def cutGroup3 : List Cut := [⟨21,10,true,(25207/40000)⟩, ⟨22,2,true,(529671/1000000)⟩, ⟨3,2,false,(53807/62500)⟩, ⟨3,10,true,(180101/250000)⟩, ⟨4,3,false,(149229/200000)⟩, ⟨14,9,true,(282763/500000)⟩, ⟨23,4,false,(53807/62500)⟩, ⟨19,1,false,(250719/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126117/1000000),(219671/500000)), ((123937/1000000),(250719/500000)), ((529671/1000000),(849989/1000000)), ((23343/55000),(149229/200000)), ((529671/1000000),(53807/62500)), ((56327/100000),(220/251)), ((145221/500000),(220/251)), ((303903/1000000),(69067/100000)), ((15859/100000),(161721/250000)), ((282763/500000),(220/251)), ((146771/200000),1), ((126191/1000000),(31657/55000)), ((123937/1000000),(31657/55000)), ((96821/125000),1)]
def cutGroup4 : List Cut := [⟨24,7,false,(69067/100000)⟩, ⟨25,0,true,(126117/1000000)⟩, ⟨26,1,true,(123937/1000000)⟩, ⟨1,5,true,(56327/100000)⟩, ⟨27,12,true,(123937/1000000)⟩, ⟨28,11,true,(126191/1000000)⟩, ⟨3,2,false,(849989/1000000)⟩, ⟨3,10,true,(146771/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126117/1000000),(219671/500000)), ((123937/1000000),(250719/500000)), ((529671/1000000),(849989/1000000)), ((23343/55000),(371913/500000)), ((529671/1000000),(53807/62500)), ((56327/100000),(873809/1000000)), ((117/400),(220/251)), ((303903/1000000),(69067/100000)), ((79857/500000),(161721/250000)), ((35403/62500),(873809/1000000)), ((146771/200000),1), ((126191/1000000),(137103/250000)), ((123937/1000000),(31657/55000)), ((775677/1000000),1)]
def cutGroup5 : List Cut := [⟨3,11,false,(137103/250000)⟩, ⟨4,3,false,(371913/500000)⟩, ⟨6,13,true,(775677/1000000)⟩, ⟨29,5,false,(873809/1000000)⟩, ⟨8,6,true,(117/400)⟩, ⟨30,9,false,(873809/1000000)⟩, ⟨11,8,true,(79857/500000)⟩, ⟨14,9,true,(35403/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨15,8,false,(630173/1000000)⟩, ⟨16,7,true,(30637/100000)⟩, ⟨18,7,false,(685631/1000000)⟩, ⟨23,4,false,(849989/1000000)⟩, ⟨19,1,false,(124971/250000)⟩, ⟨19,3,true,(212313/500000)⟩, ⟨20,4,true,(106339/200000)⟩, ⟨22,2,true,(106339/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state44, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  exact coordinate_bounds p hs hstate44


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-3870699423/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-68875346429/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((16192898933/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-613610113/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-14961579411/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((438508509/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7042657749/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3054017697/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((30270095071/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,8) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    apply Bracket.fact_intro (1,8,6) false
    change sarea (W 1) (W 8) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,6) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,6) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (1,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
          [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((37856759903/55000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (1,8,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (645663707/1250000000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93661/200000)⟩, ⟨135, false, (849989/1000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨125, false, (161161779989/200000000000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨235, false, (181513/250000)⟩, ⟨234, false, (67507044369/125000000000)⟩, ⟨19, false, (537947401/1250000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨47, false, (350007966787/500000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (65369983091/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨125, true, (17680742433/50000000000)⟩, ⟨124, true, (30872755169/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (75462487331/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (163113309933/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (645663707/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((645663707/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (138643968729/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((138643968729/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (93661/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((93661/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (849989/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((849989/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (93661/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((93661/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (161161779989/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((161161779989/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (158607693017/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((158607693017/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (181513/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((181513/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (67507044369/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((67507044369/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (537947401/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((537947401/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (186923/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((186923/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (158882493847/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((158882493847/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (350007966787/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((350007966787/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (186923/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((186923/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,5) true (65369983091/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((65369983091/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (106339/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-106339/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (111356031271/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-111356031271/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (150011/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-150011/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (17680742433/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-17680742433/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (30872755169/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-30872755169/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (75462487331/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-75462487331/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106339/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106339/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (56966548551/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-56966548551/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (163113309933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-163113309933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(1,[136, 47]), (-1,[167, 34]), (-1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 4 5 1 6 8
def clause : Clause := [[(-1,[156, 48]), (-1,[168, 45]), (1,[568, 14]), (-1,[158, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (1,6,8,4,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 0 4 1 6
def clause : Clause := [[(-1,[14, 367]), (-1,[146, 37]), (1,[16, 347]), (-1,[46, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (-1,[468, 37]), (1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (-1,[46, 347]), (1,[47, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(-1,[145, 679]), (1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C17.terms (by simpa [C17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C18.terms (by
      have h := p.upper_area.1
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 30, 26], ⟨457, false, (5759/15625)⟩⟩, ⟨.polynomial 1, [61, 51, 59, 57, 17], ⟨13, true, (23067/200000)⟩⟩, ⟨.polynomial 2, [59, 34, 56, 40, 7], ⟨48, true, (29127/250000)⟩⟩, ⟨.polynomial 3, [43, 35, 41, 37, 8], ⟨148, true, (71931/500000)⟩⟩, ⟨.polynomial 4, [60, 30, 52, 41, 16], ⟨357, true, (15561/100000)⟩⟩, ⟨.polynomial 5, [48, 31, 47, 35, 6], ⟨127, true, (28427/200000)⟩⟩, ⟨.polynomial 6, [46, 32, 43, 36, 7], ⟨137, true, (81929/500000)⟩⟩, ⟨.polynomial 7, [58, 33, 55, 37, 6], ⟨17, true, (93863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (93863/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨127, true, (28427/200000)⟩, ⟨357, true, (15561/100000)⟩, ⟨148, true, (71931/500000)⟩, ⟨48, true, (29127/250000)⟩, ⟨13, true, (23067/200000)⟩, ⟨457, false, (5759/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [29, 65, 44, 61, 1, 60, 21], ⟨136, true, (24169/250000)⟩⟩, ⟨.polynomial 9, [36, 6, 29, 63, 34, 61, 23], ⟨568, true, (57861/500000)⟩⟩, ⟨.polynomial 10, [69, 36, 53, 58, 68, 43, 24], ⟨257, true, (5831/62500)⟩⟩, ⟨.polynomial 11, [52, 31, 43, 2, 49, 38, 14], ⟨146, true, (20879/200000)⟩⟩, ⟨.polynomial 12, [68, 33, 62, 48, 10, 35, 16], ⟨67, true, (101319/1000000)⟩⟩, ⟨.polynomial 13, [65, 60, 1], ⟨14, true, (58079/200000)⟩⟩, ⟨.polynomial 14, [66, 1, 43], ⟨47, true, (287319/1000000)⟩⟩, ⟨.polynomial 15, [63, 7, 41], ⟨15, true, (279863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (279863/1000000)⟩, ⟨47, true, (287319/1000000)⟩, ⟨14, true, (58079/200000)⟩, ⟨67, true, (101319/1000000)⟩, ⟨146, true, (20879/200000)⟩, ⟨257, true, (5831/62500)⟩, ⟨568, true, (57861/500000)⟩, ⟨136, true, (24169/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [35, 16], ⟨146, true, (138127/1000000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (279863/1000000)⟩⟩, ⟨.polynomial 18, [52], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [33, 2, 66, 71, 76, 59], ⟨346, true, (54011/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [34, 3, 67, 72, 30, 20], ⟨169, false, (109091/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [34, 50, 8, 73, 76, 59, 56], ⟨368, true, (11771/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [34, 48, 14, 70, 19, 54, 18], ⟨478, true, (51941/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [34, 43, 68, 70, 77, 57, 55], ⟨456, true, (4441/31250)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (4441/31250)⟩, ⟨478, true, (51941/500000)⟩, ⟨368, true, (11771/100000)⟩, ⟨169, false, (109091/250000)⟩, ⟨346, true, (54011/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279863/1000000)⟩, ⟨146, true, (138127/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [35, 44, 69, 71, 9, 54, 1], ⟨467, true, (118523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [31, 51, 19, 14, 34, 30, 6], ⟨347, false, (131109/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 1, 62, 6, 8, 12, 18], ⟨16, true, (155373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [31, 53, 20, 22, 35, 34], ⟨237, false, (629839/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [30, 48, 6, 19, 67, 58, 5], ⟨467, true, (59797/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 55, 59, 62, 86, 85, 11], ⟨37, true, (322927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [31, 56, 60, 63, 45, 44], ⟨47, false, (612633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [32, 57, 61, 64, 17, 15], ⟨17, true, (95629/1000000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (95629/1000000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨37, true, (322927/1000000)⟩, ⟨467, true, (59797/500000)⟩, ⟨237, false, (629839/1000000)⟩, ⟨16, true, (155373/1000000)⟩, ⟨347, false, (131109/200000)⟩, ⟨467, true, (118523/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨17, true, (95629/1000000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨37, true, (322927/1000000)⟩, ⟨467, true, (59797/500000)⟩, ⟨237, false, (629839/1000000)⟩, ⟨16, true, (155373/1000000)⟩, ⟨456, true, (4441/31250)⟩, ⟨368, true, (11771/100000)⟩, ⟨169, false, (109091/250000)⟩, ⟨346, true, (54011/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279863/1000000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨568, true, (57861/500000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 22, 25, 33, 37, 39, 43, 44, 46, 49, 50, 52, 53, 54, 56, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 76, 78, 80, 81, 84, 88, 89, 90, 92] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 27, 29, 32, 16, 10], ⟨347, false, (139429/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [16, 28, 30, 33, 29, 14, 24], ⟨678, true, (9681/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 23, 24, 26, 35, 8, 32], ⟨457, true, (35777/250000)⟩⟩, ⟨.polynomial 19, [46, 45, 9], ⟨45, true, (20507/62500)⟩⟩, ⟨.polynomial 20, [47, 9, 16], ⟨14, true, (773/2000)⟩⟩, ⟨.polynomial 21, [46, 5, 32], ⟨15, true, (281629/1000000)⟩⟩, ⟨.polynomial 22, [40, 13, 4], ⟨378, true, (961/3125)⟩⟩, ⟨.polynomial 0, [4, 36, 34], ⟨145, true, (82277/250000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (82277/250000)⟩, ⟨378, true, (961/3125)⟩, ⟨15, true, (281629/1000000)⟩, ⟨14, true, (773/2000)⟩, ⟨45, true, (20507/62500)⟩, ⟨457, true, (35777/250000)⟩, ⟨678, true, (9681/100000)⟩, ⟨347, false, (139429/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [55, 1, 10, 47, 12], ⟨38, true, (93089/1000000)⟩⟩, ⟨.polynomial 2, [54, 40, 5, 45, 25], ⟨48, true, (121723/1000000)⟩⟩, ⟨.polynomial 3, [47, 41, 46, 2, 26], ⟨148, true, (153813/1000000)⟩⟩, ⟨.polynomial 24, [6, 38, 5, 40, 26], ⟨17, true, (56021/500000)⟩⟩, ⟨.polynomial 25, [7, 46, 24, 14, 55, 26, 11], ⟨16, true, (687/4000)⟩⟩, ⟨.polynomial 26, [56, 6, 41, 15, 3, 47, 12], ⟨68, true, (5017/40000)⟩⟩, ⟨.polynomial 27, [59, 38, 9, 48, 25, 17, 24], ⟨67, true, (26603/200000)⟩⟩, ⟨.polynomial 28, [53, 38, 7, 22, 50, 43, 25], ⟨568, true, (141661/1000000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (141661/1000000)⟩, ⟨67, true, (26603/200000)⟩, ⟨68, true, (5017/40000)⟩, ⟨16, true, (687/4000)⟩, ⟨17, true, (56021/500000)⟩, ⟨148, true, (153813/1000000)⟩, ⟨48, true, (121723/1000000)⟩, ⟨38, true, (93089/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 13, [59, 3, 28], ⟨14, true, (402877/1000000)⟩⟩, ⟨.polynomial 14, [60, 2, 20], ⟨47, true, (345609/1000000)⟩⟩, ⟨.polynomial 15, [59, 6, 45], ⟨15, true, (149021/500000)⟩⟩, ⟨.polynomial 17, [0], ⟨13, true, (149021/500000)⟩⟩, ⟨.polynomial 18, [12], ⟨134, false, (167723/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [22, 24, 6, 64, 12, 57, 14], ⟨368, true, (62791/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [41, 49, 10, 63, 12, 53, 11], ⟨478, true, (53051/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [41, 46, 9, 10, 19, 15, 54], ⟨456, true, (3237/20000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (3237/20000)⟩, ⟨478, true, (53051/500000)⟩, ⟨368, true, (62791/500000)⟩, ⟨134, false, (167723/250000)⟩, ⟨13, true, (149021/500000)⟩, ⟨15, true, (149021/500000)⟩, ⟨47, true, (345609/1000000)⟩, ⟨14, true, (402877/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [42, 47, 10, 11, 6, 53, 1], ⟨467, true, (127429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 0, 59, 34, 5, 8, 13], ⟨16, true, (203037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 53, 55, 23, 71, 70, 6], ⟨37, true, (329639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 54, 56, 24, 10, 8], ⟨17, true, (117541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 55, 57, 25, 44, 7], ⟨347, false, (262207/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 56, 58, 26, 57, 13, 52], ⟨678, true, (2529/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 51, 52, 54, 22, 6, 60], ⟨457, true, (78997/500000)⟩⟩, ⟨.polynomial 19, [74, 73, 7], ⟨45, true, (6957/20000)⟩⟩]
def state7 : List Endpoint := [⟨45, true, (6957/20000)⟩, ⟨457, true, (78997/500000)⟩, ⟨678, true, (2529/25000)⟩, ⟨347, false, (262207/500000)⟩, ⟨17, true, (117541/1000000)⟩, ⟨37, true, (329639/1000000)⟩, ⟨16, true, (203037/1000000)⟩, ⟨467, true, (127429/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨45, true, (6957/20000)⟩, ⟨457, true, (78997/500000)⟩, ⟨678, true, (2529/25000)⟩, ⟨347, false, (262207/500000)⟩, ⟨17, true, (117541/1000000)⟩, ⟨37, true, (329639/1000000)⟩, ⟨16, true, (203037/1000000)⟩, ⟨467, true, (127429/1000000)⟩, ⟨368, true, (62791/500000)⟩, ⟨134, false, (167723/250000)⟩, ⟨13, true, (149021/500000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨237, false, (629839/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨346, true, (54011/500000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 33, 36, 40, 41, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [43, 6, 15], ⟨14, true, (108541/250000)⟩⟩, ⟨.polynomial 21, [42, 5, 30], ⟨15, true, (303541/1000000)⟩⟩, ⟨.polynomial 29, [16, 36, 9], ⟨347, true, (328451/1000000)⟩⟩, ⟨.polynomial 22, [37, 11, 5], ⟨378, true, (159871/500000)⟩⟩, ⟨.polynomial 0, [5, 35, 33], ⟨145, true, (171997/500000)⟩⟩, ⟨.polynomial 23, [52, 1, 10, 44, 17], ⟨38, true, (19177/200000)⟩⟩, ⟨.polynomial 2, [51, 39, 6, 42, 24], ⟨48, true, (125643/1000000)⟩⟩, ⟨.polynomial 30, [52, 14, 50, 4, 18], ⟨346, true, (21821/200000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (21821/200000)⟩, ⟨48, true, (125643/1000000)⟩, ⟨38, true, (19177/200000)⟩, ⟨145, true, (171997/500000)⟩, ⟨378, true, (159871/500000)⟩, ⟨347, true, (328451/1000000)⟩, ⟨15, true, (303541/1000000)⟩, ⟨14, true, (108541/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [45, 41, 44, 3, 26], ⟨148, true, (156769/1000000)⟩⟩, ⟨.polynomial 24, [8, 38, 7, 40, 26], ⟨17, true, (123709/1000000)⟩⟩, ⟨.polynomial 8, [36, 55, 44, 9, 26, 53, 21], ⟨136, true, (6701/50000)⟩⟩, ⟨.polynomial 26, [54, 7, 41, 16, 4, 45, 14], ⟨68, true, (137443/1000000)⟩⟩, ⟨.polynomial 27, [57, 38, 11, 46, 22, 19, 21], ⟨67, true, (78139/500000)⟩⟩, ⟨.polynomial 28, [51, 38, 8, 21, 48, 43, 22], ⟨568, true, (15889/100000)⟩⟩, ⟨.polynomial 14, [57, 1, 21], ⟨47, true, (376707/1000000)⟩⟩, ⟨.polynomial 15, [56, 5, 44], ⟨15, true, (309709/1000000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (309709/1000000)⟩, ⟨47, true, (376707/1000000)⟩, ⟨568, true, (15889/100000)⟩, ⟨67, true, (78139/500000)⟩, ⟨68, true, (137443/1000000)⟩, ⟨136, true, (6701/50000)⟩, ⟨17, true, (123709/1000000)⟩, ⟨148, true, (156769/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 31, [8, 50, 23], ⟨347, true, (164767/500000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (309709/1000000)⟩⟩, ⟨.polynomial 18, [13], ⟨134, false, (328003/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [30, 26, 6, 62, 64, 2], ⟨346, true, (10927/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [31, 27, 7, 63, 14, 56, 16], ⟨368, true, (6401/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [42, 50, 11, 62, 14, 54, 12], ⟨478, true, (26777/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [42, 47, 10, 28, 22, 17, 55], ⟨456, true, (170837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [43, 48, 11, 29, 8, 54, 1], ⟨467, true, (132119/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (132119/1000000)⟩, ⟨456, true, (170837/1000000)⟩, ⟨478, true, (26777/250000)⟩, ⟨368, true, (6401/50000)⟩, ⟨346, true, (10927/100000)⟩, ⟨134, false, (328003/500000)⟩, ⟨13, true, (309709/1000000)⟩, ⟨347, true, (164767/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 0, 58, 4, 6, 23, 14], ⟨16, true, (361/1600)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 54, 56, 26, 70, 69, 7], ⟨37, true, (333317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [43, 55, 57, 27, 25, 10], ⟨17, true, (15593/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 56, 58, 28, 45, 8], ⟨347, false, (12863/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 57, 59, 29, 58, 14, 53], ⟨678, true, (104049/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [42, 52, 53, 55, 24, 6, 61], ⟨457, true, (81541/500000)⟩⟩, ⟨.polynomial 19, [73, 72, 7], ⟨45, true, (356837/1000000)⟩⟩, ⟨.polynomial 20, [74, 6, 46], ⟨14, true, (28547/62500)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (28547/62500)⟩, ⟨45, true, (356837/1000000)⟩, ⟨457, true, (81541/500000)⟩, ⟨678, true, (104049/1000000)⟩, ⟨347, false, (12863/25000)⟩, ⟨17, true, (15593/125000)⟩, ⟨37, true, (333317/1000000)⟩, ⟨16, true, (361/1600)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [73, 5, 61], ⟨15, true, (38843/125000)⟩⟩, ⟨.polynomial 29, [13, 67, 9], ⟨347, true, (334389/1000000)⟩⟩, ⟨.polynomial 32, [23, 13, 59], ⟨138, true, (2219/6250)⟩⟩, ⟨.polynomial 22, [69, 14, 6], ⟨378, true, (325069/1000000)⟩⟩, ⟨.polynomial 0, [6, 67, 65], ⟨145, true, (174541/500000)⟩⟩, ⟨.polynomial 33, [84, 2, 19, 76, 56], ⟨38, true, (24361/250000)⟩⟩, ⟨.polynomial 34, [83, 29, 6, 74, 19], ⟨48, true, (6641/50000)⟩⟩, ⟨.polynomial 30, [84, 15, 82, 5, 50], ⟨346, true, (112187/1000000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (112187/1000000)⟩, ⟨48, true, (6641/50000)⟩, ⟨38, true, (24361/250000)⟩, ⟨145, true, (174541/500000)⟩, ⟨378, true, (325069/1000000)⟩, ⟨138, true, (2219/6250)⟩, ⟨347, true, (334389/1000000)⟩, ⟨15, true, (38843/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨346, true, (112187/1000000)⟩, ⟨48, true, (6641/50000)⟩, ⟨38, true, (24361/250000)⟩, ⟨145, true, (174541/500000)⟩, ⟨378, true, (325069/1000000)⟩, ⟨15, true, (38843/125000)⟩, ⟨14, true, (28547/62500)⟩, ⟨45, true, (356837/1000000)⟩, ⟨457, true, (81541/500000)⟩, ⟨347, false, (12863/25000)⟩, ⟨37, true, (333317/1000000)⟩, ⟨16, true, (361/1600)⟩, ⟨467, true, (132119/1000000)⟩, ⟨368, true, (6401/50000)⟩, ⟨134, false, (328003/500000)⟩, ⟨13, true, (309709/1000000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [40, 36, 39, 3, 21], ⟨148, true, (157779/1000000)⟩⟩, ⟨.polynomial 24, [7, 33, 6, 35, 21], ⟨17, true, (25741/200000)⟩⟩, ⟨.polynomial 8, [31, 50, 39, 8, 21, 48, 18], ⟨136, true, (137449/1000000)⟩⟩, ⟨.polynomial 26, [49, 7, 36, 13, 4, 40, 12], ⟨68, true, (143011/1000000)⟩⟩, ⟨.polynomial 27, [52, 33, 10, 41, 19, 16, 18], ⟨67, true, (167507/1000000)⟩⟩, ⟨.polynomial 28, [46, 33, 8, 18, 43, 38, 19], ⟨568, true, (82383/500000)⟩⟩, ⟨.polynomial 14, [52, 1, 18], ⟨47, true, (196313/500000)⟩⟩, ⟨.polynomial 15, [51, 5, 39], ⟨15, true, (62941/200000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (62941/200000)⟩, ⟨47, true, (196313/500000)⟩, ⟨568, true, (82383/500000)⟩, ⟨67, true, (167507/1000000)⟩, ⟨68, true, (143011/1000000)⟩, ⟨136, true, (137449/1000000)⟩, ⟨17, true, (25741/200000)⟩, ⟨148, true, (157779/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [8, 45, 20], ⟨347, true, (168653/500000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (62941/200000)⟩⟩, ⟨.polynomial 18, [13], ⟨134, false, (325459/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 23, 6, 57, 59, 2], ⟨346, true, (11263/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [28, 24, 7, 58, 14, 51, 16], ⟨368, true, (129187/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [37, 45, 11, 57, 14, 49, 12], ⟨478, true, (54153/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [37, 42, 10, 25, 21, 17, 50], ⟨456, true, (174797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [38, 43, 11, 26, 8, 49, 1], ⟨467, true, (134887/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (134887/1000000)⟩, ⟨456, true, (174797/1000000)⟩, ⟨478, true, (54153/500000)⟩, ⟨368, true, (129187/1000000)⟩, ⟨346, true, (11263/100000)⟩, ⟨134, false, (325459/500000)⟩, ⟨13, true, (62941/200000)⟩, ⟨347, true, (168653/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 0, 53, 4, 6, 22, 14], ⟨16, true, (236761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 49, 51, 25, 65, 64, 7], ⟨37, true, (167507/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [38, 50, 52, 26, 24, 10], ⟨17, true, (12937/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 51, 53, 27, 40, 8], ⟨347, false, (511139/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 52, 54, 28, 53, 14, 48], ⟨678, true, (52517/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 47, 48, 50, 24, 6, 56], ⟨457, true, (16501/100000)⟩⟩, ⟨.polynomial 19, [68, 67, 7], ⟨45, true, (360797/1000000)⟩⟩, ⟨.polynomial 20, [69, 6, 41], ⟨14, true, (29243/62500)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (29243/62500)⟩, ⟨45, true, (360797/1000000)⟩, ⟨457, true, (16501/100000)⟩, ⟨678, true, (52517/500000)⟩, ⟨347, false, (511139/1000000)⟩, ⟨17, true, (12937/100000)⟩, ⟨37, true, (167507/500000)⟩, ⟨16, true, (236761/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [68, 5, 56], ⟨15, true, (31537/100000)⟩⟩, ⟨.polynomial 29, [13, 62, 9], ⟨347, true, (340517/1000000)⟩⟩, ⟨.polynomial 32, [23, 13, 54], ⟨138, true, (89909/250000)⟩⟩, ⟨.polynomial 22, [64, 14, 6], ⟨378, true, (327221/1000000)⟩⟩, ⟨.polynomial 0, [6, 62, 60], ⟨145, true, (35101/100000)⟩⟩, ⟨.polynomial 33, [79, 2, 19, 71, 51], ⟨38, true, (1977/20000)⟩⟩, ⟨.polynomial 34, [78, 29, 6, 69, 19], ⟨48, true, (135891/1000000)⟩⟩, ⟨.polynomial 30, [79, 15, 77, 5, 47], ⟨346, true, (22881/200000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (22881/200000)⟩, ⟨48, true, (135891/1000000)⟩, ⟨38, true, (1977/20000)⟩, ⟨145, true, (35101/100000)⟩, ⟨378, true, (327221/1000000)⟩, ⟨138, true, (89909/250000)⟩, ⟨347, true, (340517/1000000)⟩, ⟨15, true, (31537/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨346, true, (22881/200000)⟩, ⟨48, true, (135891/1000000)⟩, ⟨38, true, (1977/20000)⟩, ⟨145, true, (35101/100000)⟩, ⟨378, true, (327221/1000000)⟩, ⟨15, true, (31537/100000)⟩, ⟨14, true, (29243/62500)⟩, ⟨45, true, (360797/1000000)⟩, ⟨457, true, (16501/100000)⟩, ⟨347, false, (511139/1000000)⟩, ⟨37, true, (167507/500000)⟩, ⟨16, true, (236761/1000000)⟩, ⟨467, true, (134887/1000000)⟩, ⟨368, true, (129187/1000000)⟩, ⟨134, false, (325459/500000)⟩, ⟨13, true, (62941/200000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 3, [40, 36, 39, 3, 21], ⟨148, true, (79081/500000)⟩⟩, ⟨.polynomial 24, [7, 33, 6, 35, 21], ⟨17, true, (131349/1000000)⟩⟩, ⟨.polynomial 8, [31, 50, 39, 8, 21, 48, 18], ⟨136, true, (6957/50000)⟩⟩, ⟨.polynomial 26, [49, 7, 36, 13, 4, 40, 12], ⟨68, true, (2269/15625)⟩⟩, ⟨.polynomial 27, [52, 33, 10, 41, 19, 16, 18], ⟨67, true, (4319/25000)⟩⟩, ⟨.polynomial 28, [46, 33, 8, 18, 43, 38, 19], ⟨568, true, (167063/1000000)⟩⟩, ⟨.polynomial 14, [52, 1, 18], ⟨47, true, (400647/1000000)⟩⟩, ⟨.polynomial 15, [51, 5, 39], ⟨15, true, (317349/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (317349/1000000)⟩, ⟨47, true, (400647/1000000)⟩, ⟨568, true, (167063/1000000)⟩, ⟨67, true, (4319/25000)⟩, ⟨68, true, (2269/15625)⟩, ⟨136, true, (6957/50000)⟩, ⟨17, true, (131349/1000000)⟩, ⟨148, true, (79081/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [8, 45, 20], ⟨347, true, (85573/250000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (317349/1000000)⟩⟩, ⟨.polynomial 18, [13], ⟨134, false, (64899/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 23, 6, 57, 59, 2], ⟨346, true, (57337/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [28, 24, 7, 58, 14, 51, 16], ⟨368, true, (129843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [37, 45, 11, 57, 14, 49, 12], ⟨478, true, (108811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [37, 42, 10, 25, 21, 17, 50], ⟨456, true, (176419/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [38, 43, 11, 26, 8, 49, 1], ⟨467, true, (8517/62500)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (8517/62500)⟩, ⟨456, true, (176419/1000000)⟩, ⟨478, true, (108811/1000000)⟩, ⟨368, true, (129843/1000000)⟩, ⟨346, true, (57337/500000)⟩, ⟨134, false, (64899/100000)⟩, ⟨13, true, (317349/1000000)⟩, ⟨347, true, (85573/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 0, 53, 4, 6, 22, 14], ⟨16, true, (242169/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 49, 51, 25, 65, 64, 7], ⟨37, true, (67181/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [38, 50, 52, 26, 24, 10], ⟨17, true, (823/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 51, 53, 27, 40, 8], ⟨347, false, (254929/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 52, 54, 28, 53, 14, 48], ⟨678, true, (5271/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 47, 48, 50, 24, 6, 56], ⟨457, true, (82883/500000)⟩⟩, ⟨.polynomial 19, [68, 67, 7], ⟨45, true, (362419/1000000)⟩⟩, ⟨.polynomial 20, [69, 6, 41], ⟨14, true, (29581/62500)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (29581/62500)⟩, ⟨45, true, (362419/1000000)⟩, ⟨457, true, (82883/500000)⟩, ⟨678, true, (5271/50000)⟩, ⟨347, false, (254929/500000)⟩, ⟨17, true, (823/6250)⟩, ⟨37, true, (67181/200000)⟩, ⟨16, true, (242169/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [68, 5, 56], ⟨15, true, (3971/12500)⟩⟩, ⟨.polynomial 29, [13, 62, 9], ⟨347, true, (171973/500000)⟩⟩, ⟨.polynomial 32, [23, 13, 54], ⟨138, true, (361983/1000000)⟩⟩, ⟨.polynomial 22, [64, 14, 6], ⟨378, true, (328263/1000000)⟩⟩, ⟨.polynomial 0, [6, 62, 60], ⟨145, true, (175883/500000)⟩⟩, ⟨.polynomial 33, [79, 2, 19, 71, 51], ⟨38, true, (99581/1000000)⟩⟩, ⟨.polynomial 34, [78, 29, 6, 69, 19], ⟨48, true, (68619/500000)⟩⟩, ⟨.polynomial 30, [79, 15, 77, 5, 47], ⟨346, true, (115569/1000000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (115569/1000000)⟩, ⟨48, true, (68619/500000)⟩, ⟨38, true, (99581/1000000)⟩, ⟨145, true, (175883/500000)⟩, ⟨378, true, (328263/1000000)⟩, ⟨138, true, (361983/1000000)⟩, ⟨347, true, (171973/500000)⟩, ⟨15, true, (3971/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨346, true, (115569/1000000)⟩, ⟨48, true, (68619/500000)⟩, ⟨38, true, (99581/1000000)⟩, ⟨145, true, (175883/500000)⟩, ⟨378, true, (328263/1000000)⟩, ⟨15, true, (3971/12500)⟩, ⟨14, true, (29581/62500)⟩, ⟨45, true, (362419/1000000)⟩, ⟨457, true, (82883/500000)⟩, ⟨347, false, (254929/500000)⟩, ⟨37, true, (67181/200000)⟩, ⟨16, true, (242169/1000000)⟩, ⟨467, true, (8517/62500)⟩, ⟨368, true, (129843/1000000)⟩, ⟨134, false, (64899/100000)⟩, ⟨13, true, (317349/1000000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [40, 36, 39, 3, 21], ⟨148, true, (19789/125000)⟩⟩, ⟨.polynomial 24, [7, 33, 6, 35, 21], ⟨17, true, (132643/1000000)⟩⟩, ⟨.polynomial 8, [31, 50, 39, 8, 21, 48, 18], ⟨136, true, (139961/1000000)⟩⟩, ⟨.polynomial 26, [49, 7, 36, 13, 4, 40, 12], ⟨68, true, (146179/1000000)⟩⟩, ⟨.polynomial 27, [52, 33, 10, 41, 19, 16, 18], ⟨67, true, (7011/40000)⟩⟩, ⟨.polynomial 28, [46, 33, 8, 18, 43, 38, 19], ⟨568, true, (33613/200000)⟩⟩, ⟨.polynomial 14, [52, 1, 18], ⟨47, true, (404547/1000000)⟩⟩, ⟨.polynomial 15, [51, 5, 39], ⟨15, true, (318643/1000000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (318643/1000000)⟩, ⟨47, true, (404547/1000000)⟩, ⟨568, true, (33613/200000)⟩, ⟨67, true, (7011/40000)⟩, ⟨68, true, (146179/1000000)⟩, ⟨136, true, (139961/1000000)⟩, ⟨17, true, (132643/1000000)⟩, ⟨148, true, (19789/125000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [8, 45, 20], ⟨347, true, (344841/1000000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (318643/1000000)⟩⟩, ⟨.polynomial 18, [13], ⟨134, false, (324117/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 23, 6, 57, 59, 2], ⟨346, true, (23141/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [28, 24, 7, 58, 14, 51, 16], ⟨368, true, (130177/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [37, 45, 11, 57, 14, 49, 12], ⟨478, true, (10903/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [37, 42, 10, 25, 21, 17, 50], ⟨456, true, (177101/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [38, 43, 11, 26, 8, 49, 1], ⟨467, true, (136943/1000000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (136943/1000000)⟩, ⟨456, true, (177101/1000000)⟩, ⟨478, true, (10903/100000)⟩, ⟨368, true, (130177/1000000)⟩, ⟨346, true, (23141/200000)⟩, ⟨134, false, (324117/500000)⟩, ⟨13, true, (318643/1000000)⟩, ⟨347, true, (344841/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 0, 53, 4, 6, 22, 14], ⟨16, true, (244737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 49, 51, 25, 65, 64, 7], ⟨37, true, (21021/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [38, 50, 52, 26, 24, 10], ⟨17, true, (33201/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 51, 53, 27, 40, 8], ⟨347, false, (101871/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 52, 54, 28, 53, 14, 48], ⟨678, true, (26397/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 47, 48, 50, 24, 6, 56], ⟨457, true, (166073/1000000)⟩⟩, ⟨.polynomial 19, [68, 67, 7], ⟨45, true, (363101/1000000)⟩⟩, ⟨.polynomial 20, [69, 6, 41], ⟨14, true, (59483/125000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (59483/125000)⟩, ⟨45, true, (363101/1000000)⟩, ⟨457, true, (166073/1000000)⟩, ⟨678, true, (26397/250000)⟩, ⟨347, false, (101871/200000)⟩, ⟨17, true, (33201/250000)⟩, ⟨37, true, (21021/62500)⟩, ⟨16, true, (244737/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [68, 5, 56], ⟨15, true, (79701/250000)⟩⟩, ⟨.polynomial 29, [13, 62, 9], ⟨347, true, (21603/62500)⟩⟩, ⟨.polynomial 32, [23, 13, 54], ⟨138, true, (181569/500000)⟩⟩, ⟨.polynomial 22, [64, 14, 6], ⟨378, true, (65753/200000)⟩⟩, ⟨.polynomial 0, [6, 62, 60], ⟨145, true, (352073/1000000)⟩⟩, ⟨.polynomial 33, [79, 2, 19, 71, 51], ⟨38, true, (4997/50000)⟩⟩, ⟨.polynomial 34, [78, 29, 6, 69, 19], ⟨48, true, (17229/125000)⟩⟩, ⟨.polynomial 30, [79, 15, 77, 5, 47], ⟨346, true, (116139/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (116139/1000000)⟩, ⟨48, true, (17229/125000)⟩, ⟨38, true, (4997/50000)⟩, ⟨145, true, (352073/1000000)⟩, ⟨378, true, (65753/200000)⟩, ⟨138, true, (181569/500000)⟩, ⟨347, true, (21603/62500)⟩, ⟨15, true, (79701/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨346, true, (116139/1000000)⟩, ⟨48, true, (17229/125000)⟩, ⟨38, true, (4997/50000)⟩, ⟨145, true, (352073/1000000)⟩, ⟨378, true, (65753/200000)⟩, ⟨15, true, (79701/250000)⟩, ⟨14, true, (59483/125000)⟩, ⟨45, true, (363101/1000000)⟩, ⟨457, true, (166073/1000000)⟩, ⟨347, false, (101871/200000)⟩, ⟨37, true, (21021/62500)⟩, ⟨16, true, (244737/1000000)⟩, ⟨467, true, (136943/1000000)⟩, ⟨368, true, (130177/1000000)⟩, ⟨134, false, (324117/500000)⟩, ⟨13, true, (318643/1000000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [40, 36, 39, 3, 21], ⟨148, true, (158373/1000000)⟩⟩, ⟨.polynomial 24, [7, 33, 6, 35, 21], ⟨17, true, (66631/500000)⟩⟩, ⟨.polynomial 8, [31, 50, 39, 8, 21, 48, 18], ⟨136, true, (2807/20000)⟩⟩, ⟨.polynomial 26, [49, 7, 36, 13, 4, 40, 12], ⟨68, true, (73301/500000)⟩⟩, ⟨.polynomial 27, [52, 33, 10, 41, 19, 16, 18], ⟨67, true, (176449/1000000)⟩⟩, ⟨.polynomial 28, [46, 33, 8, 18, 43, 38, 19], ⟨568, true, (21063/125000)⟩⟩, ⟨.polynomial 14, [52, 1, 18], ⟨47, true, (50799/125000)⟩⟩, ⟨.polynomial 15, [51, 5, 39], ⟨15, true, (159631/500000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (159631/500000)⟩, ⟨47, true, (50799/125000)⟩, ⟨568, true, (21063/125000)⟩, ⟨67, true, (176449/1000000)⟩, ⟨68, true, (73301/500000)⟩, ⟨136, true, (2807/20000)⟩, ⟨17, true, (66631/500000)⟩, ⟨148, true, (158373/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [8, 45, 20], ⟨347, true, (173041/500000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (159631/500000)⟩⟩, ⟨.polynomial 18, [13], ⟨134, false, (647927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 23, 6, 57, 59, 2], ⟨346, true, (23241/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [28, 24, 7, 58, 14, 51, 16], ⟨368, true, (130341/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [37, 45, 11, 57, 14, 49, 12], ⟨478, true, (54563/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [37, 42, 10, 25, 21, 17, 50], ⟨456, true, (177393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [38, 43, 11, 26, 8, 49, 1], ⟨467, true, (68629/500000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (68629/500000)⟩, ⟨456, true, (177393/1000000)⟩, ⟨478, true, (54563/500000)⟩, ⟨368, true, (130341/1000000)⟩, ⟨346, true, (23241/200000)⟩, ⟨134, false, (647927/1000000)⟩, ⟨13, true, (159631/500000)⟩, ⟨347, true, (173041/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 0, 53, 4, 6, 22, 14], ⟨16, true, (245937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 49, 51, 25, 65, 64, 7], ⟨37, true, (16827/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [38, 50, 52, 26, 24, 10], ⟨17, true, (133339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 51, 53, 27, 40, 8], ⟨347, false, (509151/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 52, 54, 28, 53, 14, 48], ⟨678, true, (105661/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 47, 48, 50, 24, 6, 56], ⟨457, true, (166201/1000000)⟩⟩, ⟨.polynomial 19, [68, 67, 7], ⟨45, true, (363393/1000000)⟩⟩, ⟨.polynomial 20, [69, 6, 41], ⟨14, true, (59633/125000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (59633/125000)⟩, ⟨45, true, (363393/1000000)⟩, ⟨457, true, (166201/1000000)⟩, ⟨678, true, (105661/1000000)⟩, ⟨347, false, (509151/1000000)⟩, ⟨17, true, (133339/1000000)⟩, ⟨37, true, (16827/50000)⟩, ⟨16, true, (245937/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [68, 5, 56], ⟨15, true, (319339/1000000)⟩⟩, ⟨.polynomial 29, [13, 62, 9], ⟨347, true, (346463/1000000)⟩⟩, ⟨.polynomial 32, [23, 13, 54], ⟨138, true, (363691/1000000)⟩⟩, ⟨.polynomial 22, [64, 14, 6], ⟨378, true, (164501/500000)⟩⟩, ⟨.polynomial 0, [6, 62, 60], ⟨145, true, (352201/1000000)⟩⟩, ⟨.polynomial 33, [79, 2, 19, 71, 51], ⟨38, true, (6257/62500)⟩⟩, ⟨.polynomial 34, [78, 29, 6, 69, 19], ⟨48, true, (8631/62500)⟩⟩, ⟨.polynomial 30, [79, 15, 77, 5, 47], ⟨346, true, (11641/100000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (11641/100000)⟩, ⟨48, true, (8631/62500)⟩, ⟨38, true, (6257/62500)⟩, ⟨145, true, (352201/1000000)⟩, ⟨378, true, (164501/500000)⟩, ⟨138, true, (363691/1000000)⟩, ⟨347, true, (346463/1000000)⟩, ⟨15, true, (319339/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨346, true, (11641/100000)⟩, ⟨48, true, (8631/62500)⟩, ⟨38, true, (6257/62500)⟩, ⟨145, true, (352201/1000000)⟩, ⟨378, true, (164501/500000)⟩, ⟨15, true, (319339/1000000)⟩, ⟨14, true, (59633/125000)⟩, ⟨45, true, (363393/1000000)⟩, ⟨457, true, (166201/1000000)⟩, ⟨347, false, (509151/1000000)⟩, ⟨37, true, (16827/50000)⟩, ⟨16, true, (245937/1000000)⟩, ⟨467, true, (68629/500000)⟩, ⟨368, true, (130341/1000000)⟩, ⟨134, false, (647927/1000000)⟩, ⟨13, true, (159631/500000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨137, true, (81929/500000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨123, false, (158607693017/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [40, 36, 39, 3, 21], ⟨148, true, (158399/1000000)⟩⟩, ⟨.polynomial 24, [7, 33, 6, 35, 21], ⟨17, true, (133553/1000000)⟩⟩, ⟨.polynomial 8, [31, 50, 39, 8, 21, 48, 18], ⟨136, true, (140533/1000000)⟩⟩, ⟨.polynomial 26, [49, 7, 36, 13, 4, 40, 12], ⟨68, true, (14679/100000)⟩⟩, ⟨.polynomial 27, [52, 33, 10, 41, 19, 16, 18], ⟨67, true, (176991/1000000)⟩⟩, ⟨.polynomial 28, [46, 33, 8, 18, 43, 38, 19], ⟨568, true, (168699/1000000)⟩⟩, ⟨.polynomial 14, [52, 1, 18], ⟨47, true, (407249/1000000)⟩⟩, ⟨.polynomial 15, [51, 5, 39], ⟨15, true, (319553/1000000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (319553/1000000)⟩, ⟨47, true, (407249/1000000)⟩, ⟨568, true, (168699/1000000)⟩, ⟨67, true, (176991/1000000)⟩, ⟨68, true, (14679/100000)⟩, ⟨136, true, (140533/1000000)⟩, ⟨17, true, (133553/1000000)⟩, ⟨148, true, (158399/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [8, 45, 20], ⟨347, true, (86667/250000)⟩⟩, ⟨.polynomial 17, [1], ⟨13, true, (319553/1000000)⟩⟩, ⟨.polynomial 18, [13], ⟨134, false, (647799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 23, 6, 57, 59, 2], ⟨346, true, (116441/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [28, 24, 7, 58, 14, 51, 16], ⟨368, true, (130419/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [37, 45, 11, 57, 14, 49, 12], ⟨478, true, (109169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [37, 42, 10, 25, 21, 17, 50], ⟨456, true, (177519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [38, 43, 11, 26, 8, 49, 1], ⟨467, true, (27481/200000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (27481/200000)⟩, ⟨456, true, (177519/1000000)⟩, ⟨478, true, (109169/1000000)⟩, ⟨368, true, (130419/1000000)⟩, ⟨346, true, (116441/1000000)⟩, ⟨134, false, (647799/1000000)⟩, ⟨13, true, (319553/1000000)⟩, ⟨347, true, (86667/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 0, 53, 4, 6, 22, 14], ⟨16, true, (246493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 49, 51, 25, 65, 64, 7], ⟨37, true, (67327/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [38, 50, 52, 26, 24, 10], ⟨17, true, (133589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 51, 53, 27, 40, 8], ⟨347, false, (254533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 52, 54, 28, 53, 14, 48], ⟨678, true, (52847/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 47, 48, 50, 24, 6, 56], ⟨457, true, (33251/200000)⟩⟩, ⟨.polynomial 19, [68, 67, 7], ⟨45, true, (363519/1000000)⟩⟩, ⟨.polynomial 20, [69, 6, 41], ⟨14, true, (23881/50000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (23881/50000)⟩, ⟨45, true, (363519/1000000)⟩, ⟨457, true, (33251/200000)⟩, ⟨678, true, (52847/500000)⟩, ⟨347, false, (254533/500000)⟩, ⟨17, true, (133589/1000000)⟩, ⟨37, true, (67327/200000)⟩, ⟨16, true, (246493/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [68, 5, 56], ⟨15, true, (319589/1000000)⟩⟩, ⟨.polynomial 29, [13, 62, 9], ⟨347, true, (173423/500000)⟩⟩, ⟨.polynomial 32, [23, 13, 54], ⟨138, true, (22747/62500)⟩⟩, ⟨.polynomial 22, [64, 14, 6], ⟨378, true, (329113/1000000)⟩⟩, ⟨.polynomial 0, [6, 62, 60], ⟨145, true, (70451/200000)⟩⟩, ⟨.polynomial 33, [79, 2, 19, 71, 51], ⟨38, true, (100193/1000000)⟩⟩, ⟨.polynomial 34, [78, 29, 6, 69, 19], ⟨48, true, (27643/200000)⟩⟩, ⟨.polynomial 30, [79, 15, 77, 5, 47], ⟨346, true, (14567/125000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (14567/125000)⟩, ⟨48, true, (27643/200000)⟩, ⟨38, true, (100193/1000000)⟩, ⟨145, true, (70451/200000)⟩, ⟨378, true, (329113/1000000)⟩, ⟨138, true, (22747/62500)⟩, ⟨347, true, (173423/500000)⟩, ⟨15, true, (319589/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨346, true, (14567/125000)⟩, ⟨48, true, (27643/200000)⟩, ⟨38, true, (100193/1000000)⟩, ⟨145, true, (70451/200000)⟩, ⟨378, true, (329113/1000000)⟩, ⟨15, true, (319589/1000000)⟩, ⟨14, true, (23881/50000)⟩, ⟨45, true, (363519/1000000)⟩, ⟨457, true, (33251/200000)⟩, ⟨347, false, (254533/500000)⟩, ⟨37, true, (67327/200000)⟩, ⟨16, true, (246493/1000000)⟩, ⟨467, true, (27481/200000)⟩, ⟨368, true, (130419/1000000)⟩, ⟨134, false, (647799/1000000)⟩, ⟨13, true, (319553/1000000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨169, false, (109091/250000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨345, false, (93661/200000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨14, false, (186923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111356031271/250000000000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (106339/200000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 15, 16, 19, 21, 22, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 3, [38, 34, 37, 3, 20], ⟨148, true, (158409/1000000)⟩⟩, ⟨.polynomial 24, [7, 31, 6, 33, 20], ⟨17, true, (16711/125000)⟩⟩, ⟨.polynomial 26, [45, 6, 33, 12, 3, 37, 11], ⟨68, true, (146873/1000000)⟩⟩, ⟨.polynomial 27, [48, 30, 9, 38, 18, 15, 17], ⟨67, true, (4431/25000)⟩⟩, ⟨.polynomial 28, [43, 30, 7, 17, 40, 35, 18], ⟨568, true, (84393/500000)⟩⟩, ⟨.polynomial 14, [48, 1, 17], ⟨47, true, (81529/200000)⟩⟩, ⟨.polynomial 15, [48, 4, 36], ⟨15, true, (39961/125000)⟩⟩, ⟨.polynomial 31, [7, 42, 19], ⟨347, true, (346941/1000000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (346941/1000000)⟩, ⟨15, true, (39961/125000)⟩, ⟨47, true, (81529/200000)⟩, ⟨568, true, (84393/500000)⟩, ⟨67, true, (4431/25000)⟩, ⟨68, true, (146873/1000000)⟩, ⟨17, true, (16711/125000)⟩, ⟨148, true, (158409/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 17, [1], ⟨13, true, (39961/125000)⟩⟩, ⟨.polynomial 18, [12], ⟨134, false, (129549/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [33, 28, 21, 53, 32, 29], ⟨156, false, (529793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [27, 23, 7, 54, 56, 3], ⟨346, true, (2331/20000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [28, 24, 8, 55, 14, 49, 16], ⟨368, true, (16307/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [35, 43, 11, 55, 14, 47, 12], ⟨478, true, (27297/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [35, 40, 11, 25, 21, 17, 48], ⟨456, true, (88787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [36, 41, 12, 26, 9, 47, 1], ⟨467, true, (137473/1000000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (137473/1000000)⟩, ⟨456, true, (88787/500000)⟩, ⟨478, true, (27297/250000)⟩, ⟨368, true, (16307/125000)⟩, ⟨346, true, (2331/20000)⟩, ⟨156, false, (529793/1000000)⟩, ⟨134, false, (129549/200000)⟩, ⟨13, true, (39961/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 0, 51, 4, 7, 22, 14], ⟨16, true, (246749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 47, 49, 25, 62, 61, 8], ⟨37, true, (336679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [37, 48, 50, 26, 24, 11], ⟨17, true, (26741/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [38, 49, 51, 27, 39, 9], ⟨347, false, (50903/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 50, 52, 28, 51, 15, 46], ⟨678, true, (26427/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 45, 46, 48, 24, 6, 54], ⟨457, true, (83139/500000)⟩⟩, ⟨.polynomial 20, [65, 5, 40], ⟨14, true, (119469/250000)⟩⟩, ⟨.polynomial 21, [65, 4, 53], ⟨15, true, (63941/200000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (63941/200000)⟩, ⟨14, true, (119469/250000)⟩, ⟨457, true, (83139/500000)⟩, ⟨678, true, (26427/250000)⟩, ⟨347, false, (50903/100000)⟩, ⟨17, true, (26741/200000)⟩, ⟨37, true, (336679/1000000)⟩, ⟨16, true, (246749/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 29, [12, 59, 8], ⟨347, true, (347023/1000000)⟩⟩, ⟨.polynomial 22, [60, 12, 4], ⟨378, true, (82291/250000)⟩⟩, ⟨.polynomial 0, [4, 58, 56], ⟨145, true, (176139/500000)⟩⟩, ⟨.polynomial 34, [72, 26, 4, 64, 17], ⟨48, true, (34567/250000)⟩⟩, ⟨.polynomial 30, [73, 12, 71, 3, 44], ⟨346, true, (23319/200000)⟩⟩, ⟨.polynomial 3, [67, 63, 66, 2, 49], ⟨148, true, (79207/500000)⟩⟩, ⟨.polynomial 24, [7, 60, 6, 62, 49], ⟨17, true, (107/800)⟩⟩, ⟨.polynomial 26, [74, 5, 62, 13, 3, 66, 11], ⟨68, true, (146911/1000000)⟩⟩]
def state36 : List Endpoint := [⟨68, true, (146911/1000000)⟩, ⟨17, true, (107/800)⟩, ⟨148, true, (79207/500000)⟩, ⟨346, true, (23319/200000)⟩, ⟨48, true, (34567/250000)⟩, ⟨145, true, (176139/500000)⟩, ⟨378, true, (82291/250000)⟩, ⟨347, true, (347023/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨68, true, (146911/1000000)⟩, ⟨17, true, (107/800)⟩, ⟨148, true, (79207/500000)⟩, ⟨346, true, (23319/200000)⟩, ⟨48, true, (34567/250000)⟩, ⟨145, true, (176139/500000)⟩, ⟨14, true, (119469/250000)⟩, ⟨457, true, (83139/500000)⟩, ⟨347, false, (50903/100000)⟩, ⟨16, true, (246749/1000000)⟩, ⟨467, true, (137473/1000000)⟩, ⟨456, true, (88787/500000)⟩, ⟨368, true, (16307/125000)⟩, ⟨156, false, (529793/1000000)⟩, ⟨134, false, (129549/200000)⟩, ⟨13, true, (39961/125000)⟩, ⟨47, false, (612633/1000000)⟩, ⟨146, true, (138127/1000000)⟩, ⟨145, false, (138643968729/250000000000)⟩, ⟨18, false, (186923/250000)⟩, ⟨15, false, (158882493847/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (106339/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (150011/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (56966548551/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 9, 10, 12, 15, 16, 17, 19, 21, 22, 23, 48, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [39, 24, 6, 31, 15, 10, 14], ⟨67, true, (88677/500000)⟩⟩, ⟨.polynomial 28, [35, 24, 6, 13, 33, 29, 15], ⟨568, true, (21103/125000)⟩⟩, ⟨.polynomial 35, [7, 23, 19, 27, 13, 24, 15], ⟨479, true, (117257/1000000)⟩⟩, ⟨.polynomial 14, [41, 2, 13], ⟨47, true, (407827/1000000)⟩⟩, ⟨.polynomial 15, [41, 5, 31], ⟨15, true, (1279/4000)⟩⟩, ⟨.polynomial 36, [14, 5, 28], ⟨18, true, (24333/50000)⟩⟩, ⟨.polynomial 31, [9, 37, 16], ⟨347, true, (86767/250000)⟩⟩, ⟨.polynomial 37, [36, 4, 29], ⟨149, true, (303257/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (303257/1000000)⟩, ⟨347, true, (86767/250000)⟩, ⟨18, true, (24333/50000)⟩, ⟨15, true, (1279/4000)⟩, ⟨47, true, (407827/1000000)⟩, ⟨479, true, (117257/1000000)⟩, ⟨568, true, (21103/125000)⟩, ⟨67, true, (88677/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 17, [3], ⟨13, true, (1279/4000)⟩⟩, ⟨.polynomial 18, [14], ⟨134, false, (323861/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [26, 20, 9, 48, 49, 3], ⟨346, true, (116601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [31, 38, 12, 48, 15, 41, 13], ⟨478, true, (27299/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [31, 35, 12, 21, 8, 41, 0], ⟨467, true, (137503/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [21, 0, 44, 2, 4, 19, 14], ⟨16, true, (49373/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [32, 41, 43, 21, 20, 9], ⟨17, true, (66879/500000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (66879/500000)⟩, ⟨16, true, (49373/200000)⟩, ⟨467, true, (137503/1000000)⟩, ⟨478, true, (27299/250000)⟩, ⟨346, true, (116601/1000000)⟩, ⟨134, false, (323861/500000)⟩, ⟨13, true, (1279/4000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-24333/50000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((323861/500000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-303257/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-49373/200000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-66879/500000),[])]
def factor12 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-138127/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-407827/1000000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-21103/125000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (4,9,1,6) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[3, 6]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-34567/250000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (24333/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((24333/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨134, false, (323861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((323861/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (303257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((303257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (49373/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((49373/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (66879/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((66879/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (138127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((138127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (407827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((407827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (21103/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((21103/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨48, true, (34567/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((34567/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((16483/125000),(48107/125000)), ((62867/500000),(111863/250000)), ((107263/200000),(829143/1000000)), ((425499/1000000),(168311/250000)), ((107263/200000),(829143/1000000)), ((154631/250000),(868019/1000000)), ((335343/1000000),(203569/250000)), ((32323/100000),(643859/1000000)), ((90849/500000),(597013/1000000)), ((148247/250000),(868019/1000000)), ((762129/1000000),1), ((131981/1000000),(14903/31250)), ((62867/500000),(31657/55000)), ((810503/1000000),1)]

def box0 : Box := [((128089/1000000),(387149/1000000)), ((124711/1000000),(124971/250000)), ((106339/200000),(26529/31250)), ((212313/500000),(371913/500000)), ((106339/200000),(849989/1000000)), ((614749/1000000),(873809/1000000)), ((117/400),(220/251)), ((30637/100000),(685631/1000000)), ((79857/500000),(630173/1000000)), ((35403/62500),(873809/1000000)), ((737453/1000000),1), ((64113/500000),(137103/250000)), ((124711/1000000),(31657/55000)), ((775677/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(128089/1000000)⟩, ⟨1,1,true,(124711/1000000)⟩, ⟨2,0,false,(387149/1000000)⟩, ⟨2,5,true,(614749/1000000)⟩, ⟨3,12,true,(124711/1000000)⟩, ⟨4,11,true,(64113/500000)⟩, ⟨5,2,false,(26529/31250)⟩, ⟨5,10,true,(737453/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((128089/1000000),(387149/1000000)), ((124711/1000000),(124971/250000)), ((106339/200000),(26529/31250)), ((212313/500000),(169191/250000)), ((106339/200000),(849989/1000000)), ((614749/1000000),(435887/500000)), ((82987/250000),(220/251)), ((30637/100000),(334457/500000)), ((89929/500000),(630173/1000000)), ((35403/62500),(435887/500000)), ((737453/1000000),1), ((64113/500000),(272619/500000)), ((124711/1000000),(31657/55000)), ((404287/500000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(272619/500000)⟩, ⟨6,3,false,(169191/250000)⟩, ⟨7,13,true,(404287/500000)⟩, ⟨8,5,false,(435887/500000)⟩, ⟨9,6,true,(82987/250000)⟩, ⟨10,9,false,(435887/500000)⟩, ⟨11,8,true,(89929/500000)⟩, ⟨12,7,false,(334457/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128089/1000000),(387149/1000000)), ((124711/1000000),(225163/500000)), ((106339/200000),(26529/31250)), ((212501/500000),(169191/250000)), ((106339/200000),(26529/31250)), ((614749/1000000),(435887/500000)), ((82987/250000),(861201/1000000)), ((319523/1000000),(334457/500000)), ((89929/500000),(24733/40000)), ((2357/4000),(435887/500000)), ((737453/1000000),1), ((64113/500000),(272619/500000)), ((124711/1000000),(31657/55000)), ((404287/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(293969/500000)⟩, ⟨14,8,false,(24733/40000)⟩, ⟨15,7,true,(319523/1000000)⟩, ⟨16,9,true,(2357/4000)⟩, ⟨17,6,false,(861201/1000000)⟩, ⟨18,4,false,(26529/31250)⟩, ⟨19,1,false,(225163/500000)⟩, ⟨19,3,true,(212501/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64207/500000),(192557/500000)), ((125107/1000000),(225163/500000)), ((533301/1000000),(26529/31250)), ((212501/500000),(169191/250000)), ((533301/1000000),(26529/31250)), ((307537/500000),(435887/500000)), ((82987/250000),(861201/1000000)), ((319523/1000000),(659849/1000000)), ((89929/500000),(24733/40000)), ((2357/4000),(435887/500000)), ((737453/1000000),1), ((64113/500000),(8414/15625)), ((124711/1000000),(31657/55000)), ((404287/500000),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(533301/1000000)⟩, ⟨21,7,false,(659849/1000000)⟩, ⟨22,2,true,(533301/1000000)⟩, ⟨0,0,true,(64207/500000)⟩, ⟨1,1,true,(125107/1000000)⟩, ⟨23,11,false,(8414/15625)⟩, ⟨2,0,false,(192557/500000)⟩, ⟨2,5,true,(307537/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64207/500000),(192557/500000)), ((125107/1000000),(225163/500000)), ((533301/1000000),(830379/1000000)), ((212501/500000),(676293/1000000)), ((533301/1000000),(26529/31250)), ((307537/500000),(217879/250000)), ((82987/250000),(861201/1000000)), ((319523/1000000),(659849/1000000)), ((89929/500000),(24733/40000)), ((2357/4000),(435887/500000)), ((379661/500000),1), ((32121/250000),(477493/1000000)), ((125107/1000000),(31657/55000)), ((808929/1000000),1)]
def cutGroup4 : List Cut := [⟨3,12,true,(125107/1000000)⟩, ⟨4,11,true,(32121/250000)⟩, ⟨5,2,false,(830379/1000000)⟩, ⟨5,10,true,(379661/500000)⟩, ⟨5,11,false,(477493/1000000)⟩, ⟨6,3,false,(676293/1000000)⟩, ⟨7,13,true,(808929/1000000)⟩, ⟨8,5,false,(217879/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64207/500000),(192557/500000)), ((125107/1000000),(225163/500000)), ((533301/1000000),(830379/1000000)), ((212501/500000),(676293/1000000)), ((533301/1000000),(26529/31250)), ((307537/500000),(217879/250000)), ((20763/62500),(40881/50000)), ((159971/500000),(647619/1000000)), ((179999/1000000),(617083/1000000)), ((590547/1000000),(217879/250000)), ((379661/500000),1), ((32121/250000),(477493/1000000)), ((125107/1000000),(31657/55000)), ((808929/1000000),1)]
def cutGroup5 : List Cut := [⟨9,6,true,(20763/62500)⟩, ⟨10,9,false,(217879/250000)⟩, ⟨11,8,true,(179999/1000000)⟩, ⟨13,9,true,(590547/1000000)⟩, ⟨14,8,false,(617083/1000000)⟩, ⟨15,7,true,(159971/500000)⟩, ⟨17,6,false,(40881/50000)⟩, ⟨24,7,false,(647619/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16483/125000),(48107/125000)), ((62867/500000),(449943/1000000)), ((106719/200000),(830379/1000000)), ((212597/500000),(676293/1000000)), ((106719/200000),(830379/1000000)), ((307537/500000),(217879/250000)), ((20763/62500),(40881/50000)), ((159971/500000),(647619/1000000)), ((179999/1000000),(617083/1000000)), ((590547/1000000),(217879/250000)), ((379661/500000),1), ((32121/250000),(477493/1000000)), ((125107/1000000),(31657/55000)), ((808929/1000000),1)]
def cutGroup6 : List Cut := [⟨18,4,false,(830379/1000000)⟩, ⟨19,1,false,(449943/1000000)⟩, ⟨19,3,true,(212597/500000)⟩, ⟨20,4,true,(106719/200000)⟩, ⟨22,2,true,(106719/200000)⟩, ⟨0,0,true,(16483/125000)⟩, ⟨1,1,true,(62867/500000)⟩, ⟨2,0,false,(48107/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16483/125000),(48107/125000)), ((62867/500000),(449943/1000000)), ((106719/200000),(829143/1000000)), ((212597/500000),(168311/250000)), ((106719/200000),(830379/1000000)), ((154631/250000),(217879/250000)), ((20763/62500),(40881/50000)), ((159971/500000),(647619/1000000)), ((179999/1000000),(617083/1000000)), ((590547/1000000),(217879/250000)), ((762129/1000000),1), ((131981/1000000),(14903/31250)), ((62867/500000),(31657/55000)), ((810503/1000000),1)]
def cutGroup7 : List Cut := [⟨2,5,true,(154631/250000)⟩, ⟨3,12,true,(62867/500000)⟩, ⟨4,11,true,(131981/1000000)⟩, ⟨5,2,false,(829143/1000000)⟩, ⟨5,10,true,(762129/1000000)⟩, ⟨5,11,false,(14903/31250)⟩, ⟨6,3,false,(168311/250000)⟩, ⟨7,13,true,(810503/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((16483/125000),(48107/125000)), ((62867/500000),(449943/1000000)), ((106719/200000),(829143/1000000)), ((212597/500000),(168311/250000)), ((106719/200000),(830379/1000000)), ((154631/250000),(868019/1000000)), ((335343/1000000),(40881/50000)), ((32323/100000),(647619/1000000)), ((90849/500000),(597013/1000000)), ((148247/250000),(868019/1000000)), ((762129/1000000),1), ((131981/1000000),(14903/31250)), ((62867/500000),(31657/55000)), ((810503/1000000),1)]
def cutGroup8 : List Cut := [⟨8,5,false,(868019/1000000)⟩, ⟨9,6,true,(335343/1000000)⟩, ⟨10,9,false,(868019/1000000)⟩, ⟨11,8,true,(90849/500000)⟩, ⟨13,9,true,(592223/1000000)⟩, ⟨14,8,false,(597013/1000000)⟩, ⟨15,7,true,(32323/100000)⟩, ⟨16,9,true,(148247/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,6,false,(203569/250000)⟩, ⟨24,7,false,(643859/1000000)⟩, ⟨18,4,false,(829143/1000000)⟩, ⟨19,1,false,(111863/250000)⟩, ⟨19,3,true,(425499/1000000)⟩, ⟨20,4,true,(107263/200000)⟩, ⟨22,2,true,(107263/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmpp
