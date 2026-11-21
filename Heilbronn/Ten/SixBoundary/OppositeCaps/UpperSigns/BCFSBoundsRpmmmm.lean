module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/FS route BoundsRpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,4) true) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb16 := (Bracket.fact (0,4,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.2
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 56, 35], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [12, 51, 35], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [10, 52, 20], ⟨78, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [63, 55, 62, 60, 16], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [63, 53, 62, 56, 17], ⟨18, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [62, 50, 60, 56, 13], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [66, 39, 63, 48, 13], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [64, 37, 1, 41, 5], ⟨356, true, (6711/62500)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (6711/62500)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨18, true, (106073/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨78, false, (138099/200000)⟩, ⟨37, false, (138099/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 28, 58, 0, 7], ⟨357, true, (53967/500000)⟩⟩, ⟨.polynomial 9, [60, 42, 58, 1, 20], ⟨568, true, (57311/500000)⟩⟩, ⟨.polynomial 10, [60, 0, 59, 30, 9], ⟨578, true, (10891/100000)⟩⟩, ⟨.polynomial 11, [7, 32, 58, 47, 14], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [5, 38, 61, 49, 21], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [33, 6, 43, 62, 4, 58, 10], ⟨356, true, (1211/10000)⟩⟩, ⟨.polynomial 14, [65, 43, 59, 5, 63, 44, 12], ⟨568, true, (72793/500000)⟩⟩, ⟨.polynomial 15, [3, 39, 10, 42, 64, 40, 16], ⟨47, true, (50299/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (50299/500000)⟩, ⟨568, true, (72793/500000)⟩, ⟨356, true, (1211/10000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (10891/100000)⟩, ⟨568, true, (57311/500000)⟩, ⟨357, true, (53967/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 62, 65, 46, 9, 36, 27], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 17, [28, 67, 8], ⟨37, false, (675561/1000000)⟩⟩, ⟨.polynomial 18, [12, 64, 48], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 19, [27, 64, 4], ⟨56, false, (637909/1000000)⟩⟩, ⟨.polynomial 20, [66, 65, 3], ⟨78, true, (140159/500000)⟩⟩, ⟨.polynomial 21, [26, 12, 43], ⟨137, false, (675561/1000000)⟩⟩, ⟨.polynomial 22, [65, 0], ⟨123, true, (23689/250000)⟩⟩, ⟨.polynomial 23, [11], ⟨13, true, (21567/200000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (21567/200000)⟩, ⟨123, true, (23689/250000)⟩, ⟨137, false, (675561/1000000)⟩, ⟨78, true, (140159/500000)⟩, ⟨56, false, (637909/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨37, false, (675561/1000000)⟩, ⟨678, true, (47159/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [52], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 25, [61], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [38, 64, 80, 20, 74, 57, 51], ⟨167, true, (113609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [38, 18, 77, 8, 42, 34], ⟨237, false, (633739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [39, 19, 78, 9, 81, 65, 54], ⟨478, true, (1811/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [11, 59, 75, 23, 82, 66, 0], ⟨468, true, (24421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 60, 76, 24, 79, 17, 19], ⟨568, true, (36303/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [41, 58, 81, 15, 45, 37], ⟨247, false, (597/1000)⟩⟩]
def state3 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨568, true, (36303/200000)⟩, ⟨468, true, (24421/200000)⟩, ⟨478, true, (1811/15625)⟩, ⟨237, false, (633739/1000000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨568, true, (36303/200000)⟩, ⟨468, true, (24421/200000)⟩, ⟨237, false, (633739/1000000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (23689/250000)⟩, ⟨78, true, (140159/500000)⟩, ⟨56, false, (637909/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨356, true, (1211/10000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 15, 18, 19, 20, 25, 32, 34, 35, 36, 37, 39, 40, 43, 44, 45, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 62, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 89, 91, 92] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [10, 30, 49, 53, 55, 35, 2], ⟨478, true, (124359/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [11, 31, 50, 54, 53, 2], ⟨578, true, (3191/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [24, 3, 50, 56, 24], ⟨56, false, (30099/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [25, 1, 12, 56, 25], ⟨78, false, (131171/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 15, 52, 53, 63, 50, 49], ⟨236, true, (59687/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [8, 42, 49, 0, 63, 12, 56], ⟨16, true, (95177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [26, 39, 44, 18, 25, 22], ⟨569, false, (314469/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 39, 41, 43, 63, 61, 1], ⟨67, true, (30851/250000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (30851/250000)⟩, ⟨569, false, (314469/500000)⟩, ⟨16, true, (95177/1000000)⟩, ⟨236, true, (59687/500000)⟩, ⟨78, false, (131171/200000)⟩, ⟨56, false, (30099/50000)⟩, ⟨578, true, (3191/25000)⟩, ⟨478, true, (124359/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 35, 36, 38, 22, 2, 58], ⟨17, true, (19103/200000)⟩⟩, ⟨.polynomial 26, [65, 57, 11], ⟨48, true, (61621/200000)⟩⟩, ⟨.polynomial 27, [63, 2, 40], ⟨56, true, (77351/250000)⟩⟩, ⟨.polynomial 28, [6, 55, 48], ⟨237, true, (152687/500000)⟩⟩, ⟨.polynomial 29, [50, 49, 16], ⟨137, true, (299609/1000000)⟩⟩, ⟨.polynomial 30, [45, 43, 17], ⟨156, true, (299609/1000000)⟩⟩, ⟨.polynomial 3, [73, 28, 72, 71, 39], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 5, [72, 63, 30, 4, 37], ⟨36, true, (26987/250000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (26987/250000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (299609/1000000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨237, true, (152687/500000)⟩, ⟨56, true, (77351/250000)⟩, ⟨48, true, (61621/200000)⟩, ⟨17, true, (19103/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [75, 29, 73, 61, 37], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 31, [25, 30, 62, 56, 38], ⟨138, true, (98011/1000000)⟩⟩, ⟨.polynomial 32, [60, 0, 58, 57, 24], ⟨358, true, (53153/500000)⟩⟩, ⟨.polynomial 8, [76, 49, 72, 31, 16], ⟨357, true, (31481/250000)⟩⟩, ⟨.polynomial 10, [73, 21, 72, 50, 17], ⟨578, true, (67629/500000)⟩⟩, ⟨.polynomial 11, [6, 52, 71, 60, 39], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 13, [52, 5, 59, 74, 2, 70, 18], ⟨356, true, (13013/100000)⟩⟩, ⟨.polynomial 16, [4, 15, 75, 60, 6, 53, 46], ⟨678, true, (49489/500000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (49489/500000)⟩, ⟨356, true, (13013/100000)⟩, ⟨15, true, (21621/200000)⟩, ⟨578, true, (67629/500000)⟩, ⟨357, true, (31481/250000)⟩, ⟨358, true, (53153/500000)⟩, ⟨138, true, (98011/1000000)⟩, ⟨38, true, (97783/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 17, [47, 77, 4], ⟨37, false, (657571/1000000)⟩⟩, ⟨.polynomial 18, [9, 17, 62], ⟨37, true, (5068/15625)⟩⟩, ⟨.polynomial 20, [18, 74, 2], ⟨78, true, (157691/500000)⟩⟩, ⟨.polynomial 33, [15, 27], ⟨234, true, (31791/250000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (31791/250000)⟩⟩, ⟨.polynomial 23, [7], ⟨13, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 71, 86, 14, 21, 17, 64], ⟨167, true, (116171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [54, 11, 84, 5, 57, 52], ⟨237, false, (627179/1000000)⟩⟩]
def state7 : List Endpoint := [⟨237, false, (627179/1000000)⟩, ⟨167, true, (116171/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (31791/250000)⟩, ⟨234, true, (31791/250000)⟩, ⟨78, true, (157691/500000)⟩, ⟨37, true, (5068/15625)⟩, ⟨37, false, (657571/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 69, 24, 16, 22, 72, 31], ⟨468, true, (12857/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 70, 25, 17, 85, 14, 12], ⟨568, true, (3034/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 64, 26, 87, 24, 69, 1], ⟨478, true, (65863/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [32, 65, 27, 88, 87, 1], ⟨578, true, (68607/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [58, 2, 84, 25, 58], ⟨56, false, (589319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [59, 1, 10, 90, 59], ⟨78, false, (646281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 14, 86, 30, 97, 26, 83], ⟨236, true, (3089/25000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [7, 76, 83, 0, 97, 9, 30], ⟨16, true, (19147/200000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (19147/200000)⟩, ⟨236, true, (3089/25000)⟩, ⟨78, false, (646281/1000000)⟩, ⟨56, false, (589319/1000000)⟩, ⟨578, true, (68607/500000)⟩, ⟨478, true, (65863/500000)⟩, ⟨568, true, (3034/15625)⟩, ⟨468, true, (12857/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨16, true, (19147/200000)⟩, ⟨236, true, (3089/25000)⟩, ⟨78, false, (646281/1000000)⟩, ⟨56, false, (589319/1000000)⟩, ⟨478, true, (65863/500000)⟩, ⟨568, true, (3034/15625)⟩, ⟨468, true, (12857/100000)⟩, ⟨167, true, (116171/1000000)⟩, ⟨123, true, (31791/250000)⟩, ⟨356, true, (13013/100000)⟩, ⟨15, true, (21621/200000)⟩, ⟨358, true, (53153/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨156, true, (299609/1000000)⟩, ⟨56, true, (77351/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 9, 11, 17, 18, 21, 23, 26, 29, 40, 45, 46, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 92, 93, 96, 97, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [22, 13, 39, 9, 21, 18], ⟨569, false, (312823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 35, 36, 38, 53, 15, 1], ⟨67, true, (128407/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 31, 32, 34, 12, 2, 51], ⟨17, true, (95651/1000000)⟩⟩, ⟨.polynomial 26, [55, 51, 9], ⟨48, true, (31457/100000)⟩⟩, ⟨.polynomial 27, [55, 2, 36], ⟨56, true, (314407/1000000)⟩⟩, ⟨.polynomial 28, [6, 50, 43], ⟨237, true, (7739/25000)⟩⟩, ⟨.polynomial 29, [45, 44, 13], ⟨137, true, (302171/1000000)⟩⟩, ⟨.polynomial 30, [41, 39, 14], ⟨156, true, (302171/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (302171/1000000)⟩, ⟨137, true, (302171/1000000)⟩, ⟨237, true, (7739/25000)⟩, ⟨56, true, (314407/1000000)⟩, ⟨48, true, (31457/100000)⟩, ⟨17, true, (95651/1000000)⟩, ⟨67, true, (128407/1000000)⟩, ⟨569, false, (312823/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [63, 18, 62, 61, 35], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 5, [62, 57, 21, 4, 33], ⟨36, true, (13589/125000)⟩⟩, ⟨.polynomial 6, [65, 21, 63, 56, 33], ⟨38, true, (24711/250000)⟩⟩, ⟨.polynomial 31, [19, 22, 57, 51, 34], ⟨138, true, (103667/1000000)⟩⟩, ⟨.polynomial 32, [55, 0, 53, 52, 29], ⟨358, true, (4291/40000)⟩⟩, ⟨.polynomial 8, [66, 45, 64, 22, 16], ⟨357, true, (26011/200000)⟩⟩, ⟨.polynomial 10, [65, 19, 64, 46, 17], ⟨578, true, (70081/500000)⟩⟩, ⟨.polynomial 11, [6, 48, 64, 55, 35], ⟨15, true, (10811/100000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (10811/100000)⟩, ⟨578, true, (70081/500000)⟩, ⟨357, true, (26011/200000)⟩, ⟨358, true, (4291/40000)⟩, ⟨138, true, (103667/1000000)⟩, ⟨38, true, (24711/250000)⟩, ⟨36, true, (13589/125000)⟩, ⟨13, true, (108109/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [48, 5, 54, 66, 2, 64, 18], ⟨356, true, (26561/200000)⟩⟩, ⟨.polynomial 16, [4, 15, 67, 55, 6, 49, 42], ⟨678, true, (312/3125)⟩⟩, ⟨.polynomial 17, [43, 69, 4], ⟨37, false, (2042/3125)⟩⟩, ⟨.polynomial 18, [9, 17, 57], ⟨37, true, (330119/1000000)⟩⟩, ⟨.polynomial 33, [14, 35], ⟨234, true, (128907/1000000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (128907/1000000)⟩⟩, ⟨.polynomial 23, [6], ⟨13, true, (10811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 65, 75, 13, 20, 16, 58], ⟨167, true, (11647/100000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (11647/100000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (128907/1000000)⟩, ⟨234, true, (128907/1000000)⟩, ⟨37, true, (330119/1000000)⟩, ⟨37, false, (2042/3125)⟩, ⟨678, true, (312/3125)⟩, ⟨356, true, (26561/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 10, 75, 4, 13, 48], ⟨78, false, (80369/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [50, 11, 76, 5, 53, 48], ⟨237, false, (625673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 64, 24, 16, 22, 67, 30], ⟨468, true, (130977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 65, 25, 17, 77, 14, 12], ⟨568, true, (196251/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 60, 26, 79, 24, 64, 1], ⟨478, true, (66979/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [53, 1, 77, 24, 53], ⟨56, false, (146811/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 12, 78, 28, 85, 24, 76], ⟨236, true, (31081/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 69, 76, 0, 85, 8, 28], ⟨16, true, (23943/250000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (23943/250000)⟩, ⟨236, true, (31081/250000)⟩, ⟨56, false, (146811/250000)⟩, ⟨478, true, (66979/500000)⟩, ⟨568, true, (196251/1000000)⟩, ⟨468, true, (130977/1000000)⟩, ⟨237, false, (625673/1000000)⟩, ⟨78, false, (80369/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (23943/250000)⟩, ⟨236, true, (31081/250000)⟩, ⟨56, false, (146811/250000)⟩, ⟨478, true, (66979/500000)⟩, ⟨568, true, (196251/1000000)⟩, ⟨468, true, (130977/1000000)⟩, ⟨78, false, (80369/125000)⟩, ⟨167, true, (11647/100000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (128907/1000000)⟩, ⟨356, true, (26561/200000)⟩, ⟨15, true, (10811/100000)⟩, ⟨358, true, (4291/40000)⟩, ⟨38, true, (24711/250000)⟩, ⟨156, true, (302171/1000000)⟩, ⟨56, true, (314407/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 15, 16, 19, 21, 24, 27, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [22, 14, 37, 10, 21, 19], ⟨569, false, (624671/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 33, 34, 36, 50, 16, 1], ⟨67, true, (129221/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 29, 30, 32, 13, 2, 48], ⟨17, true, (47831/500000)⟩⟩, ⟨.polynomial 26, [52, 48, 8], ⟨48, true, (316977/1000000)⟩⟩, ⟨.polynomial 27, [52, 2, 34], ⟨56, true, (315221/1000000)⟩⟩, ⟨.polynomial 28, [6, 47, 41], ⟨237, true, (77581/250000)⟩⟩, ⟨.polynomial 30, [38, 36, 13], ⟨156, true, (30247/100000)⟩⟩, ⟨.polynomial 5, [57, 52, 20, 2, 31], ⟨36, true, (1706/15625)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (1706/15625)⟩, ⟨156, true, (30247/100000)⟩, ⟨237, true, (77581/250000)⟩, ⟨56, true, (315221/1000000)⟩, ⟨48, true, (316977/1000000)⟩, ⟨17, true, (47831/500000)⟩, ⟨67, true, (129221/1000000)⟩, ⟨569, false, (624671/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [60, 20, 58, 51, 31], ⟨38, true, (98963/1000000)⟩⟩, ⟨.polynomial 31, [18, 21, 52, 47, 32], ⟨138, true, (104079/1000000)⟩⟩, ⟨.polynomial 32, [50, 0, 49, 48, 28], ⟨358, true, (21469/200000)⟩⟩, ⟨.polynomial 8, [61, 41, 59, 21, 13], ⟨357, true, (65469/500000)⟩⟩, ⟨.polynomial 10, [60, 16, 59, 42, 14], ⟨578, true, (70493/500000)⟩⟩, ⟨.polynomial 13, [43, 4, 49, 60, 1, 58, 19], ⟨356, true, (133637/1000000)⟩⟩, ⟨.polynomial 16, [3, 12, 61, 50, 5, 44, 39], ⟨678, true, (49981/500000)⟩⟩, ⟨.polynomial 17, [40, 63, 3], ⟨37, false, (652557/1000000)⟩⟩]
def state14 : List Endpoint := [⟨37, false, (652557/1000000)⟩, ⟨678, true, (49981/500000)⟩, ⟨356, true, (133637/1000000)⟩, ⟨578, true, (70493/500000)⟩, ⟨357, true, (65469/500000)⟩, ⟨358, true, (21469/200000)⟩, ⟨138, true, (104079/1000000)⟩, ⟨38, true, (98963/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [8, 14, 52], ⟨37, true, (66281/200000)⟩⟩, ⟨.polynomial 33, [11, 33], ⟨234, true, (5169/40000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (5169/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [44, 7, 67, 2, 10, 43], ⟨78, false, (80257/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [45, 8, 68, 3, 46, 43], ⟨237, false, (625351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [5, 57, 19, 13, 17, 60, 24], ⟨468, true, (131773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [6, 58, 20, 14, 69, 11, 9], ⟨568, true, (196581/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [25, 53, 21, 71, 19, 57, 1], ⟨478, true, (13461/100000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (13461/100000)⟩, ⟨568, true, (196581/1000000)⟩, ⟨468, true, (131773/1000000)⟩, ⟨237, false, (625351/1000000)⟩, ⟨78, false, (80257/125000)⟩, ⟨123, true, (5169/40000)⟩, ⟨234, true, (5169/40000)⟩, ⟨37, true, (66281/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [48, 1, 69, 19, 48], ⟨56, false, (293457/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 10, 70, 23, 77, 19, 68], ⟨236, true, (62239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 62, 68, 0, 77, 34, 23], ⟨16, true, (2993/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [49, 20, 64, 13, 48, 46], ⟨569, false, (624367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 60, 61, 63, 77, 23, 1], ⟨67, true, (64677/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 56, 57, 59, 40, 2, 75], ⟨17, true, (5979/62500)⟩⟩, ⟨.polynomial 26, [79, 75, 8], ⟨48, true, (317773/1000000)⟩⟩, ⟨.polynomial 27, [79, 2, 61], ⟨56, true, (157677/500000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (157677/500000)⟩, ⟨48, true, (317773/1000000)⟩, ⟨17, true, (5979/62500)⟩, ⟨67, true, (64677/500000)⟩, ⟨569, false, (624367/1000000)⟩, ⟨16, true, (2993/31250)⟩, ⟨236, true, (62239/500000)⟩, ⟨56, false, (293457/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨56, true, (157677/500000)⟩, ⟨48, true, (317773/1000000)⟩, ⟨17, true, (5979/62500)⟩, ⟨67, true, (64677/500000)⟩, ⟨236, true, (62239/500000)⟩, ⟨56, false, (293457/500000)⟩, ⟨478, true, (13461/100000)⟩, ⟨568, true, (196581/1000000)⟩, ⟨78, false, (80257/125000)⟩, ⟨123, true, (5169/40000)⟩, ⟨356, true, (133637/1000000)⟩, ⟨358, true, (21469/200000)⟩, ⟨38, true, (98963/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 6, 7, 8, 9, 12, 13, 18, 21, 23, 40, 48, 49, 50, 52, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [4, 34, 29], ⟨237, true, (155239/500000)⟩⟩, ⟨.polynomial 5, [42, 38, 13, 1, 20], ⟨36, true, (54621/500000)⟩⟩, ⟨.polynomial 6, [45, 13, 43, 37, 20], ⟨38, true, (24743/250000)⟩⟩, ⟨.polynomial 31, [12, 14, 38, 33, 21], ⟨138, true, (13017/125000)⟩⟩, ⟨.polynomial 32, [36, 0, 35, 34, 20], ⟨358, true, (21471/200000)⟩⟩, ⟨.polynomial 8, [46, 28, 44, 15, 10], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [45, 13, 44, 29, 11], ⟨578, true, (141117/1000000)⟩⟩, ⟨.polynomial 13, [30, 4, 36, 45, 1, 44, 15], ⟨356, true, (26771/200000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (26771/200000)⟩, ⟨578, true, (141117/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨358, true, (21471/200000)⟩, ⟨138, true, (13017/125000)⟩, ⟨38, true, (24743/250000)⟩, ⟨36, true, (54621/500000)⟩, ⟨237, true, (155239/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [3, 11, 46, 37, 5, 31, 28], ⟨678, true, (99981/1000000)⟩⟩, ⟨.polynomial 17, [29, 48, 3], ⟨37, false, (10193/15625)⟩⟩, ⟨.polynomial 18, [8, 13, 39], ⟨37, true, (82899/250000)⟩⟩, ⟨.polynomial 33, [10, 25], ⟨234, true, (129289/1000000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (129289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [33, 7, 52, 2, 10, 32], ⟨78, false, (12837/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [34, 8, 53, 3, 35, 32], ⟨237, false, (625277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [5, 44, 18, 13, 16, 46, 21], ⟨468, true, (132011/1000000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (132011/1000000)⟩, ⟨237, false, (625277/1000000)⟩, ⟨78, false, (12837/20000)⟩, ⟨123, true, (129289/1000000)⟩, ⟨234, true, (129289/1000000)⟩, ⟨37, true, (82899/250000)⟩, ⟨37, false, (10193/15625)⟩, ⟨678, true, (99981/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [6, 45, 19, 14, 54, 11, 9], ⟨568, true, (196641/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [22, 40, 20, 56, 18, 44, 1], ⟨478, true, (67399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [37, 1, 55, 18, 37], ⟨56, false, (293427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 10, 56, 22, 62, 18, 54], ⟨236, true, (124511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 49, 54, 0, 62, 33, 22], ⟨16, true, (95777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 46, 47, 49, 61, 21, 0], ⟨67, true, (207/1600)⟩⟩, ⟨.polynomial 26, [62, 59, 6], ⟨48, true, (318011/1000000)⟩⟩, ⟨.polynomial 27, [62, 1, 46], ⟨56, true, (2523/8000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (2523/8000)⟩, ⟨48, true, (318011/1000000)⟩, ⟨67, true, (207/1600)⟩, ⟨16, true, (95777/1000000)⟩, ⟨236, true, (124511/1000000)⟩, ⟨56, false, (293427/500000)⟩, ⟨478, true, (67399/500000)⟩, ⟨568, true, (196641/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 28, [4, 58, 53], ⟨237, true, (310511/1000000)⟩⟩, ⟨.polynomial 5, [66, 62, 22, 1, 44], ⟨36, true, (1707/15625)⟩⟩, ⟨.polynomial 6, [69, 21, 67, 61, 44], ⟨38, true, (98973/1000000)⟩⟩, ⟨.polynomial 31, [14, 22, 62, 57, 45], ⟨138, true, (104147/1000000)⟩⟩, ⟨.polynomial 32, [60, 0, 59, 58, 44], ⟨358, true, (107357/1000000)⟩⟩, ⟨.polynomial 8, [70, 52, 68, 21, 10], ⟨357, true, (131191/1000000)⟩⟩, ⟨.polynomial 10, [69, 13, 68, 53, 11], ⟨578, true, (141141/1000000)⟩⟩, ⟨.polynomial 13, [54, 4, 60, 69, 1, 68, 17], ⟨356, true, (26781/200000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (26781/200000)⟩, ⟨578, true, (141141/1000000)⟩, ⟨357, true, (131191/1000000)⟩, ⟨358, true, (107357/1000000)⟩, ⟨138, true, (104147/1000000)⟩, ⟨38, true, (98973/1000000)⟩, ⟨36, true, (1707/15625)⟩, ⟨237, true, (310511/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨356, true, (26781/200000)⟩, ⟨578, true, (141141/1000000)⟩, ⟨357, true, (131191/1000000)⟩, ⟨358, true, (107357/1000000)⟩, ⟨38, true, (98973/1000000)⟩, ⟨36, true, (1707/15625)⟩, ⟨237, true, (310511/1000000)⟩, ⟨56, true, (2523/8000)⟩, ⟨48, true, (318011/1000000)⟩, ⟨67, true, (207/1600)⟩, ⟨16, true, (95777/1000000)⟩, ⟨56, false, (293427/500000)⟩, ⟨478, true, (67399/500000)⟩, ⟨17, true, (5979/62500)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 34, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [3, 9, 37, 28, 4, 22, 20], ⟨678, true, (6249/62500)⟩⟩, ⟨.polynomial 17, [21, 39, 3], ⟨37, false, (40769/62500)⟩⟩, ⟨.polynomial 18, [7, 11, 30], ⟨37, true, (331623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [23, 5, 41, 0, 7, 22], ⟨78, false, (320901/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [2, 32, 13, 9, 12, 34, 16], ⟨468, true, (1651/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [3, 33, 14, 10, 42, 8, 6], ⟨568, true, (196653/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [17, 28, 15, 44, 14, 32, 1], ⟨478, true, (134851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [26, 1, 43, 14, 26], ⟨56, false, (293421/500000)⟩⟩]
def state21 : List Endpoint := [⟨56, false, (293421/500000)⟩, ⟨478, true, (134851/1000000)⟩, ⟨568, true, (196653/1000000)⟩, ⟨468, true, (1651/12500)⟩, ⟨78, false, (320901/500000)⟩, ⟨37, true, (331623/1000000)⟩, ⟨37, false, (40769/62500)⟩, ⟨678, true, (6249/62500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 7, 44, 17, 49, 14, 42], ⟨236, true, (62259/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 33, 34, 36, 48, 16, 19], ⟨67, true, (129379/1000000)⟩⟩, ⟨.polynomial 35, [15, 0, 38], ⟨37, true, (331627/1000000)⟩⟩, ⟨.polynomial 26, [50, 47, 6], ⟨48, true, (994/3125)⟩⟩, ⟨.polynomial 27, [50, 2, 34], ⟨56, true, (315379/1000000)⟩⟩, ⟨.polynomial 28, [4, 46, 41], ⟨237, true, (155259/500000)⟩⟩, ⟨.polynomial 8, [54, 36, 52, 14, 6], ⟨357, true, (65601/500000)⟩⟩, ⟨.polynomial 10, [53, 9, 52, 37, 7], ⟨578, true, (70573/500000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (70573/500000)⟩, ⟨357, true, (65601/500000)⟩, ⟨237, true, (155259/500000)⟩, ⟨56, true, (315379/1000000)⟩, ⟨48, true, (994/3125)⟩, ⟨37, true, (331627/1000000)⟩, ⟨67, true, (129379/1000000)⟩, ⟨236, true, (62259/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [38, 20, 44, 53, 1, 52, 12], ⟨356, true, (133917/1000000)⟩⟩, ⟨.polynomial 17, [37, 55, 2], ⟨37, false, (652293/1000000)⟩⟩, ⟨.polynomial 33, [4, 32], ⟨234, true, (64653/500000)⟩⟩, ⟨.polynomial 34, [0], ⟨123, true, (64653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [40, 5, 58, 9, 24, 39], ⟨78, false, (641791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 49, 11, 26, 9, 51, 14], ⟨468, true, (132099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 50, 12, 27, 59, 25, 6], ⟨568, true, (12291/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [15, 45, 13, 61, 11, 49, 1], ⟨478, true, (26973/200000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (26973/200000)⟩, ⟨568, true, (12291/62500)⟩, ⟨468, true, (132099/1000000)⟩, ⟨78, false, (641791/1000000)⟩, ⟨123, true, (64653/500000)⟩, ⟨234, true, (64653/500000)⟩, ⟨37, false, (652293/1000000)⟩, ⟨356, true, (133917/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [43, 1, 60, 11, 43], ⟨56, false, (586839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 24, 61, 15, 66, 11, 59], ⟨236, true, (124519/1000000)⟩⟩, ⟨.polynomial 26, [65, 62, 4], ⟨48, true, (318099/1000000)⟩⟩, ⟨.polynomial 28, [1, 60, 55], ⟨237, true, (310519/1000000)⟩⟩, ⟨.polynomial 31, [8, 31, 62, 57, 46], ⟨138, true, (2083/20000)⟩⟩, ⟨.polynomial 32, [60, 0, 59, 58, 45], ⟨358, true, (53679/500000)⟩⟩, ⟨.polynomial 8, [70, 52, 68, 13, 5], ⟨357, true, (26241/200000)⟩⟩, ⟨.polynomial 16, [1, 21, 68, 59, 35, 53, 51], ⟨678, true, (19997/200000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (19997/200000)⟩, ⟨357, true, (26241/200000)⟩, ⟨358, true, (53679/500000)⟩, ⟨138, true, (2083/20000)⟩, ⟨237, true, (310519/1000000)⟩, ⟨48, true, (318099/1000000)⟩, ⟨236, true, (124519/1000000)⟩, ⟨56, false, (586839/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨678, true, (19997/200000)⟩, ⟨357, true, (26241/200000)⟩, ⟨358, true, (53679/500000)⟩, ⟨237, true, (310519/1000000)⟩, ⟨48, true, (318099/1000000)⟩, ⟨56, false, (586839/1000000)⟩, ⟨478, true, (26973/200000)⟩, ⟨37, true, (331627/1000000)⟩, ⟨67, true, (129379/1000000)⟩, ⟨38, true, (98973/1000000)⟩, ⟨36, true, (1707/15625)⟩, ⟨16, true, (95777/1000000)⟩, ⟨17, true, (5979/62500)⟩, ⟨345, false, (153/500)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 7, 8, 21, 22, 36, 37, 42, 45, 47, 50, 51, 52, 53, 54, 55, 57, 58, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [16, 30, 1], ⟨37, false, (65229/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [17, 2, 31, 8, 10, 16], ⟨78, false, (160447/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [1, 24, 10, 12, 6, 25, 8], ⟨468, true, (26421/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [8, 21, 11, 33, 7, 24, 0], ⟨478, true, (13487/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 4, 32, 12, 37, 7, 30], ⟨236, true, (3113/25000)⟩⟩, ⟨.polynomial 26, [36, 33, 2], ⟨48, true, (63621/200000)⟩⟩, ⟨.polynomial 28, [1, 31, 28], ⟨237, true, (7763/25000)⟩⟩, ⟨.polynomial 6, [40, 9, 39, 33, 21], ⟨38, true, (49487/500000)⟩⟩]
def state25 : List Endpoint := [⟨38, true, (49487/500000)⟩, ⟨237, true, (7763/25000)⟩, ⟨48, true, (63621/200000)⟩, ⟨236, true, (3113/25000)⟩, ⟨478, true, (13487/100000)⟩, ⟨468, true, (26421/200000)⟩, ⟨78, false, (160447/250000)⟩, ⟨37, false, (65229/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 13, [26, 0, 30, 37, 9, 36, 6], ⟨356, true, (837/6250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 31, 17, 19, 3, 32, 5], ⟨468, true, (66053/500000)⟩⟩, ⟨.polynomial 26, [41, 38, 0], ⟨48, true, (159053/500000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (159053/500000)⟩, ⟨468, true, (66053/500000)⟩, ⟨356, true, (837/6250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-159053/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-3113/25000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-95777/1000000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-7763/25000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-5979/62500),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-837/6250),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-26241/200000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (159053/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((159053/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (3113/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((3113/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (95777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((95777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (7763/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((7763/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (5979/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((5979/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (837/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((837/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (26241/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((26241/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(522219/1000000)), ((477781/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((58903/250000),(735677/1000000)), ((43301/200000),(629477/1000000)), ((73903/500000),(367799/500000)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(260199/500000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((31/251),(220/251)), ((165367/1000000),(326619/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((10962/15625),1), ((31/251),(553493/1000000)), ((31/251),(31657/55000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(446507/1000000)⟩, ⟨1,11,false,(558389/1000000)⟩, ⟨2,10,true,(10962/15625)⟩, ⟨2,11,false,(553493/1000000)⟩, ⟨3,4,true,(446507/1000000)⟩, ⟨4,13,true,(611627/1000000)⟩, ⟨5,7,true,(165367/1000000)⟩, ⟨6,7,false,(326619/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(522219/1000000)), ((477781/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((25439/200000),(29703/40000)), ((165367/1000000),(326619/500000)), ((25409/200000),(74529/100000)), ((412383/1000000),(220/251)), ((10962/15625),1), ((31/251),(553493/1000000)), ((31/251),(67777/125000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(67777/125000)⟩, ⟨7,6,true,(25439/200000)⟩, ⟨8,1,false,(522219/1000000)⟩, ⟨8,2,true,(477781/1000000)⟩, ⟨8,9,true,(412383/1000000)⟩, ⟨9,8,true,(25409/200000)⟩, ⟨10,6,false,(29703/40000)⟩, ⟨11,8,false,(74529/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(522219/1000000)), ((477781/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((117437/500000),(29703/40000)), ((43301/200000),(629477/1000000)), ((9051/62500),(74529/100000)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(260199/500000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(43301/200000)⟩, ⟨13,9,true,(258709/500000)⟩, ⟨14,7,true,(43301/200000)⟩, ⟨15,8,true,(9051/62500)⟩, ⟨2,11,false,(532221/1000000)⟩, ⟨6,7,false,(629477/1000000)⟩, ⟨6,12,false,(260199/500000)⟩, ⟨16,6,true,(117437/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨17,6,false,(737981/1000000)⟩, ⟨18,8,false,(735961/1000000)⟩, ⟨15,8,true,(73903/500000)⟩, ⟨16,6,true,(58903/250000)⟩, ⟨17,6,false,(735677/1000000)⟩, ⟨18,8,false,(367799/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAPR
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
  exact coordinate_bounds p hs hstate26


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-235335265021/6902500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((284651559993/5500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((13069749/157502500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7274638426979/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3346900862617/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb16 := (Bracket.fact (0,4,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨567, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (_hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(522219/1000000)), ((477781/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((58903/250000),(735587/1000000)), ((43301/200000),(629477/1000000)), ((73903/500000),(22987/31250)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(260199/500000)), ((611627/1000000),1)]

def cutGroup0 : List Cut := [⟨0,6,false,(735587/1000000)⟩, ⟨1,8,false,(22987/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact coordinate_bounds p hbox hs hb


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmm
