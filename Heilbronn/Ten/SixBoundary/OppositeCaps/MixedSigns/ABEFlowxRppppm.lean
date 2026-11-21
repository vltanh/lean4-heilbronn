module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion

/-! The scalar contradiction of the AB/EF route rppppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppppm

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

open MixedSigns.AB_EF (base)

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,5) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (0,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [[(1,[12, 268]), (-1,[26, 128]), (-1,[28, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(1,[35, 137]), (-1,[13, 357]), (-1,[37, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [[(-1,[36, 128]), (1,[368, 12]), (-1,[68, 123]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 2 1 6
def clause : Clause := [[(1,[12, 356]), (-1,[126, 35]), (-1,[16, 235]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 7 0 2 1 6
def clause : Clause := [[(1,[12, 367]), (-1,[126, 37]), (-1,[16, 237]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [[(-1,[12, 478]), (-1,[128, 47]), (1,[18, 247]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(1,[24, 16]), (-1,[12, 46]), (-1,[26, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,5,6,8⟩
def clause : Clause := [[(1,[235, 368]), (-1,[236, 358]), (-1,[238, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (1,[136, 24]), (-1,[126, 34]), (-1,[236, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.quad (3,8,4,5) [7] true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (1,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(1,[14, 157]), (-1,[15, 147]), (-1,[17, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel),
    support_pent_clause p.domain hs (1,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 51, 42], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [12, 52, 31], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 2, [8, 48, 40], ⟨368, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [4, 28, 25], ⟨347, false, (194791/500000)⟩⟩, ⟨.polynomial 4, [56, 35, 54, 36, 16], ⟨128, true, (3269/15625)⟩⟩, ⟨.polynomial 5, [56, 0, 55, 35, 16], ⟨268, true, (104761/1000000)⟩⟩, ⟨.polynomial 6, [43, 36, 41, 38, 5], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 7, [55, 34, 51, 36, 16], ⟨358, true, (17471/125000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (17471/125000)⟩, ⟨123, true, (3819/40000)⟩, ⟨268, true, (104761/1000000)⟩, ⟨128, true, (3269/15625)⟩, ⟨347, false, (194791/500000)⟩, ⟨368, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 33, 53, 34, 16], ⟨137, true, (164701/1000000)⟩⟩, ⟨.polynomial 9, [56, 1, 53, 35, 17], ⟨138, true, (44897/250000)⟩⟩, ⟨.polynomial 10, [59, 40, 52, 3, 56, 42, 21], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 11, [57, 6, 49, 4, 55, 41, 22], ⟨368, true, (125247/1000000)⟩⟩, ⟨.polynomial 12, [42, 60, 52, 48, 63, 38, 23], ⟨356, true, (101049/500000)⟩⟩, ⟨.polynomial 13, [56, 38, 32, 61, 54, 39, 14], ⟨17, true, (18223/100000)⟩⟩, ⟨.polynomial 14, [34, 39, 31, 40, 33, 1, 15], ⟨167, true, (146309/1000000)⟩⟩, ⟨.polynomial 15, [45, 60, 55, 49, 66, 6, 26], ⟨367, true, (28791/250000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (28791/250000)⟩, ⟨167, true, (146309/1000000)⟩, ⟨17, true, (18223/100000)⟩, ⟨356, true, (101049/500000)⟩, ⟨368, true, (125247/1000000)⟩, ⟨346, true, (6857/40000)⟩, ⟨138, true, (44897/250000)⟩, ⟨137, true, (164701/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 35, 41, 59, 61, 39, 16], ⟨57, true, (113949/1000000)⟩⟩, ⟨.polynomial 17, [69, 33, 12, 58, 67, 36, 20], ⟨247, true, (94757/1000000)⟩⟩, ⟨.polynomial 18, [66, 34, 10, 59, 62, 40, 14], ⟨58, true, (201283/1000000)⟩⟩, ⟨.polynomial 19, [70, 57, 13], ⟨28, true, (290761/1000000)⟩⟩, ⟨.polynomial 20, [66, 62, 9], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 21, [67, 60, 5], ⟨37, true, (75291/250000)⟩⟩, ⟨.polynomial 22, [68, 60, 10], ⟨38, true, (311247/1000000)⟩⟩, ⟨.polynomial 23, [64, 6, 45], ⟨45, true, (299949/1000000)⟩⟩]
def state2 : List Endpoint := [⟨45, true, (299949/1000000)⟩, ⟨38, true, (311247/1000000)⟩, ⟨37, true, (75291/250000)⟩, ⟨34, true, (14297/40000)⟩, ⟨28, true, (290761/1000000)⟩, ⟨58, true, (201283/1000000)⟩, ⟨247, true, (94757/1000000)⟩, ⟨57, true, (113949/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [65, 10, 43], ⟨14, true, (36823/100000)⟩⟩, ⟨.polynomial 25, [44, 42, 10], ⟨146, true, (332309/1000000)⟩⟩, ⟨.polynomial 26, [78], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 27, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 28, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [40, 59, 69, 80, 9, 24], ⟨268, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [41, 60, 70, 81, 9, 67, 58], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [42, 61, 71, 82, 79, 67, 57], ⟨356, true, (23523/100000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨268, true, (26821/250000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨146, true, (332309/1000000)⟩, ⟨14, true, (36823/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [43, 62, 72, 83, 10, 66, 23], ⟨367, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [44, 63, 73, 84, 10, 66, 23], ⟨368, true, (158411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, true⟩, [45, 64, 74, 85, 38, 36], ⟨146, false, (132383/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 5, 73, 86, 76, 17, 51], ⟨467, true, (93283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [42, 2, 74, 82, 84, 17], ⟨56, true, (50549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [43, 3, 75, 83, 49, 74, 68], ⟨246, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [44, 4, 76, 84, 11, 64, 52], ⟨156, true, (1517/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [43, 58, 25, 80, 18, 67], ⟨347, true, (96563/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (96563/1000000)⟩, ⟨156, true, (1517/6250)⟩, ⟨246, false, (436973/1000000)⟩, ⟨56, true, (50549/500000)⟩, ⟨467, true, (93283/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨367, true, (153053/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (96563/1000000)⟩, ⟨156, true, (1517/6250)⟩, ⟨246, false, (436973/1000000)⟩, ⟨56, true, (50549/500000)⟩, ⟨467, true, (93283/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨368, true, (158411/1000000)⟩, ⟨367, true, (153053/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨146, true, (332309/1000000)⟩, ⟨14, true, (36823/100000)⟩, ⟨45, true, (299949/1000000)⟩, ⟨123, true, (3819/40000)⟩, ⟨347, false, (194791/500000)⟩, ⟨368, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 33, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 81, 82, 86, 87, 91, 92, 93] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [21, 38, 41, 0, 56, 14, 12], ⟨17, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [22, 39, 42, 1, 41, 14, 2], ⟨167, true, (9799/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 0, 6, 38, 52, 18, 51], ⟨237, true, (23337/250000)⟩⟩, ⟨.polynomial 29, [18, 14], ⟨58, true, (16223/62500)⟩⟩, ⟨.polynomial 30, [59, 58, 13], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 31, [60, 8, 13], ⟨35, true, (26833/62500)⟩⟩, ⟨.polynomial 32, [61, 58, 13], ⟨37, true, (339053/1000000)⟩⟩, ⟨.polynomial 2, [62, 58, 13], ⟨38, true, (344411/1000000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (344411/1000000)⟩, ⟨37, true, (339053/1000000)⟩, ⟨35, true, (26833/62500)⟩, ⟨34, true, (81371/200000)⟩, ⟨58, true, (16223/62500)⟩, ⟨237, true, (23337/250000)⟩, ⟨167, true, (9799/62500)⟩, ⟨17, true, (293417/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [61, 7, 44], ⟨14, true, (479417/1000000)⟩⟩, ⟨.polynomial 3, [9, 50, 47], ⟨345, true, (282563/1000000)⟩⟩, ⟨.polynomial 34, [68, 64, 67, 1, 40], ⟨16, true, (102221/1000000)⟩⟩, ⟨.polynomial 35, [5, 62, 66, 7, 36], ⟨56, true, (27827/250000)⟩⟩, ⟨.polynomial 6, [62, 57, 61, 59, 14], ⟨123, true, (2753/25000)⟩⟩, ⟨.polynomial 7, [7, 56, 5, 3, 41], ⟨358, true, (163517/1000000)⟩⟩, ⟨.polynomial 8, [70, 55, 7, 56, 41], ⟨137, true, (9689/50000)⟩⟩, ⟨.polynomial 9, [71, 1, 7, 57, 42], ⟨138, true, (218821/1000000)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (218821/1000000)⟩, ⟨137, true, (9689/50000)⟩, ⟨358, true, (163517/1000000)⟩, ⟨123, true, (2753/25000)⟩, ⟨56, true, (27827/250000)⟩, ⟨16, true, (102221/1000000)⟩, ⟨345, true, (282563/1000000)⟩, ⟨14, true, (479417/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [65, 2, 64, 24, 34], ⟨235, true, (95187/1000000)⟩⟩, ⟨.polynomial 37, [4, 71, 62, 12, 66, 8, 47], ⟨136, true, (16787/125000)⟩⟩, ⟨.polynomial 38, [13, 63, 62, 75, 9, 67, 44], ⟨246, true, (184691/1000000)⟩⟩, ⟨.polynomial 16, [13, 55, 60, 10, 12, 58, 39], ⟨57, true, (144197/1000000)⟩⟩, ⟨.polynomial 39, [76, 54, 4, 73, 12, 56, 42], ⟨347, true, (52011/500000)⟩⟩, ⟨.polynomial 40, [78, 75, 2], ⟨24, true, (370691/1000000)⟩⟩, ⟨.polynomial 41, [79, 11, 67], ⟨12, true, (288221/1000000)⟩⟩, ⟨.polynomial 42, [78, 11, 31], ⟨35, true, (219769/500000)⟩⟩]
def state7 : List Endpoint := [⟨35, true, (219769/500000)⟩, ⟨12, true, (288221/1000000)⟩, ⟨24, true, (370691/1000000)⟩, ⟨347, true, (52011/500000)⟩, ⟨57, true, (144197/1000000)⟩, ⟨246, true, (184691/1000000)⟩, ⟨136, true, (16787/125000)⟩, ⟨235, true, (95187/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [79, 13, 6], ⟨13, true, (329517/1000000)⟩⟩, ⟨.polynomial 23, [78, 5, 63], ⟨45, true, (330197/1000000)⟩⟩, ⟨.polynomial 44, [37], ⟨358, true, (1/5)⟩⟩, ⟨.polynomial 45, [18, 46], ⟨146, true, (22717/62500)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (288221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [59, 10, 83, 86, 6, 20], ⟨16, true, (12933/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [59, 75, 0, 87, 25, 80, 74], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [60, 76, 1, 88, 7, 14, 73], ⟨356, true, (239723/1000000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (239723/1000000)⟩, ⟨346, true, (115731/500000)⟩, ⟨16, true, (12933/125000)⟩, ⟨15, true, (288221/1000000)⟩, ⟨146, true, (22717/62500)⟩, ⟨358, true, (1/5)⟩, ⟨45, true, (330197/1000000)⟩, ⟨13, true, (329517/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [61, 77, 2, 89, 25, 29, 17], ⟨367, true, (167621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [62, 78, 3, 90, 25, 81, 17], ⟨368, true, (86973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [59, 0, 85, 89, 10, 30], ⟨56, true, (56479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 1, 86, 90, 88, 14, 69], ⟨467, true, (4739/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [61, 2, 87, 91, 7, 78, 68], ⟨156, true, (248371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [58, 75, 78, 16, 12, 28, 8], ⟨17, true, (162893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [59, 76, 79, 17, 20, 10, 1], ⟨167, true, (191941/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [44, 0, 3, 75, 89, 26, 88], ⟨237, true, (95451/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (95451/1000000)⟩, ⟨167, true, (191941/1000000)⟩, ⟨17, true, (162893/500000)⟩, ⟨156, true, (248371/1000000)⟩, ⟨467, true, (4739/50000)⟩, ⟨56, true, (56479/500000)⟩, ⟨368, true, (86973/500000)⟩, ⟨367, true, (167621/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (95451/1000000)⟩, ⟨17, true, (162893/500000)⟩, ⟨56, true, (56479/500000)⟩, ⟨368, true, (86973/500000)⟩, ⟨367, true, (167621/1000000)⟩, ⟨356, true, (239723/1000000)⟩, ⟨346, true, (115731/500000)⟩, ⟨16, true, (12933/125000)⟩, ⟨358, true, (1/5)⟩, ⟨45, true, (330197/1000000)⟩, ⟨24, true, (370691/1000000)⟩, ⟨136, true, (16787/125000)⟩, ⟨123, true, (2753/25000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨368, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 2, 5, 6, 7, 8, 9, 10, 13, 14, 18, 22, 27, 42, 45, 50, 51, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [9, 16], ⟨58, true, (17859/62500)⟩⟩, ⟨.polynomial 1, [54, 8, 44], ⟨12, true, (36183/125000)⟩⟩, ⟨.polynomial 30, [54, 53, 8], ⟨34, true, (208731/500000)⟩⟩, ⟨.polynomial 31, [55, 5, 8], ⟨35, true, (445681/1000000)⟩⟩, ⟨.polynomial 46, [56, 11, 15], ⟨13, true, (8269/25000)⟩⟩, ⟨.polynomial 32, [57, 54, 9], ⟨37, true, (353621/1000000)⟩⟩, ⟨.polynomial 2, [58, 54, 9], ⟨38, true, (179973/500000)⟩⟩, ⟨.polynomial 33, [57, 8, 42], ⟨14, true, (255893/500000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (255893/500000)⟩, ⟨38, true, (179973/500000)⟩, ⟨37, true, (353621/1000000)⟩, ⟨13, true, (8269/25000)⟩, ⟨35, true, (445681/1000000)⟩, ⟨34, true, (208731/500000)⟩, ⟨12, true, (36183/125000)⟩, ⟨58, true, (17859/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [6, 59, 61, 0, 37], ⟨16, true, (53997/500000)⟩⟩, ⟨.polynomial 35, [5, 57, 61, 8, 34], ⟨56, true, (5909/50000)⟩⟩, ⟨.polynomial 8, [5, 49, 4, 50, 37], ⟨137, true, (103163/500000)⟩⟩, ⟨.polynomial 9, [6, 19, 4, 51, 38], ⟨138, true, (249767/1000000)⟩⟩, ⟨.polynomial 36, [58, 20, 57, 17, 30], ⟨235, true, (104969/1000000)⟩⟩, ⟨.polynomial 37, [25, 64, 56, 10, 59, 5, 42], ⟨136, true, (17511/125000)⟩⟩, ⟨.polynomial 38, [11, 57, 56, 67, 6, 60, 40], ⟨246, true, (95373/500000)⟩⟩, ⟨.polynomial 16, [11, 50, 54, 7, 9, 53, 35], ⟨57, true, (7571/50000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (7571/50000)⟩, ⟨246, true, (95373/500000)⟩, ⟨136, true, (17511/125000)⟩, ⟨235, true, (104969/1000000)⟩, ⟨138, true, (249767/1000000)⟩, ⟨137, true, (103163/500000)⟩, ⟨56, true, (5909/50000)⟩, ⟨16, true, (53997/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 39, [11, 49, 4, 66, 9, 51, 38], ⟨347, true, (23231/200000)⟩⟩, ⟨.polynomial 47, [27, 45, 9], ⟨124, true, (44907/100000)⟩⟩, ⟨.polynomial 40, [71, 69, 3], ⟨24, true, (188373/500000)⟩⟩, ⟨.polynomial 41, [72, 10, 62], ⟨12, true, (146997/500000)⟩⟩, ⟨.polynomial 42, [72, 10, 25], ⟨35, true, (450903/1000000)⟩⟩, ⟨.polynomial 43, [73, 12, 7], ⟨13, true, (170541/500000)⟩⟩, ⟨.polynomial 23, [72, 6, 59], ⟨45, true, (16871/50000)⟩⟩, ⟨.polynomial 45, [15, 42], ⟨146, true, (388013/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (388013/1000000)⟩, ⟨45, true, (16871/50000)⟩, ⟨13, true, (170541/500000)⟩, ⟨35, true, (450903/1000000)⟩, ⟨12, true, (146997/500000)⟩, ⟨24, true, (188373/500000)⟩, ⟨124, true, (44907/100000)⟩, ⟨347, true, (23231/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [4], ⟨15, true, (146997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [54, 10, 76, 78, 5, 17], ⟨16, true, (21721/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [54, 69, 0, 79, 23, 73, 68], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [55, 70, 1, 80, 6, 14, 67], ⟨356, true, (123873/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [56, 71, 2, 81, 22, 28, 17], ⟨367, true, (2183/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [57, 72, 3, 82, 22, 74, 17], ⟨368, true, (2299/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [55, 0, 78, 82, 9, 29], ⟨56, true, (7439/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 1, 79, 83, 81, 14, 64], ⟨467, true, (96741/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (96741/1000000)⟩, ⟨56, true, (7439/62500)⟩, ⟨368, true, (2299/12500)⟩, ⟨367, true, (2183/12500)⟩, ⟨356, true, (123873/500000)⟩, ⟨346, true, (116869/500000)⟩, ⟨16, true, (21721/200000)⟩, ⟨15, true, (146997/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 2, 80, 84, 7, 72, 63], ⟨156, true, (50443/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [54, 70, 72, 16, 11, 25, 8], ⟨17, true, (42099/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [55, 71, 73, 17, 20, 10, 1], ⟨167, true, (101387/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [49, 0, 3, 70, 82, 47, 81], ⟨237, true, (47751/500000)⟩⟩, ⟨.polynomial 29, [13, 52], ⟨58, true, (58399/200000)⟩⟩, ⟨.polynomial 1, [90, 11, 80], ⟨12, true, (58921/200000)⟩⟩, ⟨.polynomial 30, [90, 89, 11], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 31, [91, 8, 11], ⟨35, true, (45977/100000)⟩⟩]
def state14 : List Endpoint := [⟨35, true, (45977/100000)⟩, ⟨34, true, (209869/500000)⟩, ⟨12, true, (58921/200000)⟩, ⟨58, true, (58399/200000)⟩, ⟨237, true, (47751/500000)⟩, ⟨167, true, (101387/500000)⟩, ⟨17, true, (42099/125000)⟩, ⟨156, true, (50443/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨35, true, (45977/100000)⟩, ⟨34, true, (209869/500000)⟩, ⟨12, true, (58921/200000)⟩, ⟨58, true, (58399/200000)⟩, ⟨237, true, (47751/500000)⟩, ⟨17, true, (42099/125000)⟩, ⟨368, true, (2299/12500)⟩, ⟨367, true, (2183/12500)⟩, ⟨356, true, (123873/500000)⟩, ⟨16, true, (21721/200000)⟩, ⟨24, true, (188373/500000)⟩, ⟨124, true, (44907/100000)⟩, ⟨136, true, (17511/125000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨368, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 10, 11, 12, 14, 21, 22, 26, 48, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [53, 9, 12], ⟨13, true, (341693/1000000)⟩⟩, ⟨.polynomial 32, [54, 51, 8], ⟨37, true, (1127/3125)⟩⟩, ⟨.polynomial 2, [55, 51, 8], ⟨38, true, (1156/3125)⟩⟩, ⟨.polynomial 33, [54, 8, 39], ⟨14, true, (65349/125000)⟩⟩, ⟨.polynomial 34, [6, 56, 58, 0, 34], ⟨16, true, (11017/100000)⟩⟩, ⟨.polynomial 35, [5, 54, 58, 8, 31], ⟨56, true, (60733/500000)⟩⟩, ⟨.polynomial 6, [54, 50, 53, 17, 20], ⟨123, true, (115367/1000000)⟩⟩, ⟨.polynomial 8, [6, 47, 5, 48, 35], ⟨137, true, (42177/200000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (42177/200000)⟩, ⟨123, true, (115367/1000000)⟩, ⟨56, true, (60733/500000)⟩, ⟨16, true, (11017/100000)⟩, ⟨14, true, (65349/125000)⟩, ⟨38, true, (1156/3125)⟩, ⟨37, true, (1127/3125)⟩, ⟨13, true, (341693/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [7, 21, 5, 49, 36], ⟨138, true, (257091/1000000)⟩⟩, ⟨.polynomial 36, [56, 22, 55, 17, 28], ⟨235, true, (26721/250000)⟩⟩, ⟨.polynomial 37, [3, 62, 54, 11, 57, 6, 40], ⟨136, true, (71293/500000)⟩⟩, ⟨.polynomial 38, [12, 55, 54, 65, 7, 58, 38], ⟨246, true, (96309/500000)⟩⟩, ⟨.polynomial 16, [12, 48, 52, 8, 10, 51, 33], ⟨57, true, (155071/1000000)⟩⟩, ⟨.polynomial 39, [12, 47, 4, 64, 10, 49, 36], ⟨347, true, (59821/500000)⟩⟩, ⟨.polynomial 47, [24, 43, 10], ⟨124, true, (466131/1000000)⟩⟩, ⟨.polynomial 40, [69, 67, 3], ⟨24, true, (189309/500000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (189309/500000)⟩, ⟨124, true, (466131/1000000)⟩, ⟨347, true, (59821/500000)⟩, ⟨57, true, (155071/1000000)⟩, ⟨246, true, (96309/500000)⟩, ⟨136, true, (71293/500000)⟩, ⟨235, true, (26721/250000)⟩, ⟨138, true, (257091/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [70, 11, 60], ⟨12, true, (29617/100000)⟩⟩, ⟨.polynomial 42, [70, 11, 25], ⟨35, true, (115553/250000)⟩⟩, ⟨.polynomial 43, [71, 13, 7], ⟨13, true, (86439/250000)⟩⟩, ⟨.polynomial 23, [70, 6, 57], ⟨45, true, (341071/1000000)⟩⟩, ⟨.polynomial 45, [16, 40], ⟨146, true, (396357/1000000)⟩⟩, ⟨.polynomial 26, [4], ⟨15, true, (29617/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [52, 10, 74, 76, 5, 18], ⟨16, true, (110381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [52, 67, 0, 77, 24, 71, 66], ⟨346, true, (117113/500000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (117113/500000)⟩, ⟨16, true, (110381/1000000)⟩, ⟨15, true, (29617/100000)⟩, ⟨146, true, (396357/1000000)⟩, ⟨45, true, (341071/1000000)⟩, ⟨13, true, (86439/250000)⟩, ⟨35, true, (115553/250000)⟩, ⟨12, true, (29617/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [53, 68, 1, 78, 6, 14, 65], ⟨356, true, (125633/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [54, 69, 2, 79, 23, 29, 17], ⟨367, true, (177153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [55, 70, 3, 80, 23, 72, 17], ⟨368, true, (187631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [53, 0, 76, 80, 9, 30], ⟨56, true, (121861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 1, 77, 81, 79, 14, 62], ⟨467, true, (12163/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [55, 2, 78, 82, 7, 70, 61], ⟨156, true, (50741/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [52, 68, 70, 16, 11, 26, 8], ⟨17, true, (170399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [53, 69, 71, 17, 20, 10, 1], ⟨167, true, (103343/500000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (103343/500000)⟩, ⟨17, true, (170399/500000)⟩, ⟨156, true, (50741/200000)⟩, ⟨467, true, (12163/125000)⟩, ⟨56, true, (121861/1000000)⟩, ⟨368, true, (187631/1000000)⟩, ⟨367, true, (177153/1000000)⟩, ⟨356, true, (125633/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [47, 0, 3, 68, 80, 25, 79], ⟨237, true, (3009/31250)⟩⟩, ⟨.polynomial 29, [13, 50], ⟨58, true, (147577/500000)⟩⟩, ⟨.polynomial 1, [88, 11, 78], ⟨12, true, (296381/1000000)⟩⟩, ⟨.polynomial 30, [88, 87, 11], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 31, [89, 8, 11], ⟨35, true, (466127/1000000)⟩⟩, ⟨.polynomial 46, [90, 14, 26], ⟨13, true, (345967/1000000)⟩⟩, ⟨.polynomial 32, [91, 88, 12], ⟨37, true, (363153/1000000)⟩⟩, ⟨.polynomial 2, [92, 88, 12], ⟨38, true, (373631/1000000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (373631/1000000)⟩, ⟨37, true, (363153/1000000)⟩, ⟨13, true, (345967/1000000)⟩, ⟨35, true, (466127/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨12, true, (296381/1000000)⟩, ⟨58, true, (147577/500000)⟩, ⟨237, true, (3009/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨38, true, (373631/1000000)⟩, ⟨37, true, (363153/1000000)⟩, ⟨13, true, (345967/1000000)⟩, ⟨35, true, (466127/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨12, true, (296381/1000000)⟩, ⟨58, true, (147577/500000)⟩, ⟨237, true, (3009/31250)⟩, ⟨17, true, (170399/500000)⟩, ⟨356, true, (125633/500000)⟩, ⟨24, true, (189309/500000)⟩, ⟨124, true, (466131/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨368, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 24, 25, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [50, 8, 35], ⟨14, true, (263399/500000)⟩⟩, ⟨.polynomial 34, [6, 52, 54, 0, 30], ⟨16, true, (2219/20000)⟩⟩, ⟨.polynomial 35, [5, 50, 54, 8, 27], ⟨56, true, (30751/250000)⟩⟩, ⟨.polynomial 6, [50, 46, 49, 14, 16], ⟨123, true, (59499/500000)⟩⟩, ⟨.polynomial 8, [6, 43, 5, 44, 31], ⟨137, true, (42511/200000)⟩⟩, ⟨.polynomial 9, [7, 17, 5, 45, 32], ⟨138, true, (259863/1000000)⟩⟩, ⟨.polynomial 36, [52, 18, 51, 15, 24], ⟨235, true, (4309/40000)⟩⟩, ⟨.polynomial 37, [3, 58, 50, 11, 53, 6, 36], ⟨136, true, (143681/1000000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (143681/1000000)⟩, ⟨235, true, (4309/40000)⟩, ⟨138, true, (259863/1000000)⟩, ⟨137, true, (42511/200000)⟩, ⟨123, true, (59499/500000)⟩, ⟨56, true, (30751/250000)⟩, ⟨16, true, (2219/20000)⟩, ⟨14, true, (263399/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [12, 51, 50, 61, 7, 54, 34], ⟨246, true, (193251/1000000)⟩⟩, ⟨.polynomial 16, [12, 44, 48, 8, 10, 47, 29], ⟨57, true, (6261/40000)⟩⟩, ⟨.polynomial 39, [12, 43, 4, 60, 10, 45, 32], ⟨347, true, (120971/1000000)⟩⟩, ⟨.polynomial 47, [21, 39, 10], ⟨124, true, (472009/1000000)⟩⟩, ⟨.polynomial 40, [65, 63, 3], ⟨24, true, (379251/1000000)⟩⟩, ⟨.polynomial 41, [66, 11, 56], ⟨12, true, (5939/20000)⟩⟩, ⟨.polynomial 42, [66, 11, 23], ⟨35, true, (46727/100000)⟩⟩, ⟨.polynomial 43, [67, 13, 7], ⟨13, true, (347631/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (347631/1000000)⟩, ⟨35, true, (46727/100000)⟩, ⟨12, true, (5939/20000)⟩, ⟨24, true, (379251/1000000)⟩, ⟨124, true, (472009/1000000)⟩, ⟨347, true, (120971/1000000)⟩, ⟨57, true, (6261/40000)⟩, ⟨246, true, (193251/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [66, 6, 53], ⟨45, true, (13701/40000)⟩⟩, ⟨.polynomial 48, [6, 12, 52], ⟨134, true, (213263/500000)⟩⟩, ⟨.polynomial 45, [17, 37], ⟨146, true, (199697/500000)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (5939/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [49, 11, 71, 73, 6, 19], ⟨16, true, (55513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [49, 64, 0, 74, 25, 68, 3], ⟨346, true, (234783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [50, 65, 1, 75, 7, 15, 62], ⟨356, true, (252831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [51, 66, 2, 76, 24, 30, 18], ⟨367, true, (357/2000)⟩⟩]
def state22 : List Endpoint := [⟨367, true, (357/2000)⟩, ⟨356, true, (252831/1000000)⟩, ⟨346, true, (234783/1000000)⟩, ⟨16, true, (55513/500000)⟩, ⟨15, true, (5939/20000)⟩, ⟨146, true, (199697/500000)⟩, ⟨134, true, (213263/500000)⟩, ⟨45, true, (13701/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [52, 67, 3, 77, 24, 69, 18], ⟨368, true, (94511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [50, 0, 73, 77, 10, 31], ⟨56, true, (123189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 1, 74, 78, 76, 15, 59], ⟨467, true, (97519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [52, 2, 75, 79, 7, 67, 58], ⟨156, true, (254259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [49, 65, 67, 17, 12, 27, 8], ⟨17, true, (85569/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [50, 66, 68, 18, 21, 10, 1], ⟨167, true, (104119/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [44, 0, 3, 65, 77, 26, 76], ⟨237, true, (9683/100000)⟩⟩, ⟨.polynomial 29, [14, 47], ⟨58, true, (296413/1000000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (296413/1000000)⟩, ⟨237, true, (9683/100000)⟩, ⟨167, true, (104119/500000)⟩, ⟨17, true, (85569/250000)⟩, ⟨156, true, (254259/1000000)⟩, ⟨467, true, (97519/1000000)⟩, ⟨56, true, (123189/1000000)⟩, ⟨368, true, (94511/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨58, true, (296413/1000000)⟩, ⟨237, true, (9683/100000)⟩, ⟨17, true, (85569/250000)⟩, ⟨56, true, (123189/1000000)⟩, ⟨368, true, (94511/500000)⟩, ⟨367, true, (357/2000)⟩, ⟨356, true, (252831/1000000)⟩, ⟨346, true, (234783/1000000)⟩, ⟨16, true, (55513/500000)⟩, ⟨134, true, (213263/500000)⟩, ⟨24, true, (379251/1000000)⟩, ⟨124, true, (472009/1000000)⟩, ⟨136, true, (143681/1000000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨368, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 3, 6, 7, 8, 9, 10, 11, 14, 19, 20, 24, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [53, 8, 43], ⟨12, true, (148513/500000)⟩⟩, ⟨.polynomial 30, [53, 52, 8], ⟨34, true, (420783/1000000)⟩⟩, ⟨.polynomial 31, [54, 5, 8], ⟨35, true, (23451/50000)⟩⟩, ⟨.polynomial 46, [55, 11, 15], ⟨13, true, (347707/1000000)⟩⟩, ⟨.polynomial 32, [56, 53, 9], ⟨37, true, (729/2000)⟩⟩, ⟨.polynomial 2, [57, 53, 9], ⟨38, true, (187511/500000)⟩⟩, ⟨.polynomial 33, [56, 8, 42], ⟨14, true, (132069/250000)⟩⟩, ⟨.polynomial 34, [6, 58, 60, 0, 37], ⟨16, true, (27809/250000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (27809/250000)⟩, ⟨14, true, (132069/250000)⟩, ⟨38, true, (187511/500000)⟩, ⟨37, true, (729/2000)⟩, ⟨13, true, (347707/1000000)⟩, ⟨35, true, (23451/50000)⟩, ⟨34, true, (420783/1000000)⟩, ⟨12, true, (148513/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [5, 56, 60, 8, 34], ⟨56, true, (4947/40000)⟩⟩, ⟨.polynomial 6, [56, 52, 55, 20, 23], ⟨123, true, (120249/1000000)⟩⟩, ⟨.polynomial 8, [6, 50, 5, 51, 38], ⟨137, true, (13337/62500)⟩⟩, ⟨.polynomial 9, [7, 24, 5, 52, 39], ⟨138, true, (130467/500000)⟩⟩, ⟨.polynomial 36, [58, 25, 57, 18, 31], ⟨235, true, (54049/500000)⟩⟩, ⟨.polynomial 37, [3, 64, 56, 11, 59, 6, 43], ⟨136, true, (36031/250000)⟩⟩, ⟨.polynomial 38, [12, 57, 23, 67, 7, 60, 41], ⟨246, true, (38767/200000)⟩⟩, ⟨.polynomial 16, [12, 51, 55, 8, 10, 54, 36], ⟨57, true, (157179/1000000)⟩⟩]
def state25 : List Endpoint := [⟨57, true, (157179/1000000)⟩, ⟨246, true, (38767/200000)⟩, ⟨136, true, (36031/250000)⟩, ⟨235, true, (54049/500000)⟩, ⟨138, true, (130467/500000)⟩, ⟨137, true, (13337/62500)⟩, ⟨123, true, (120249/1000000)⟩, ⟨56, true, (4947/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [12, 50, 4, 66, 10, 52, 39], ⟨347, true, (12149/100000)⟩⟩, ⟨.polynomial 47, [27, 46, 10], ⟨124, true, (11853/25000)⟩⟩, ⟨.polynomial 40, [71, 69, 3], ⟨24, true, (75967/200000)⟩⟩, ⟨.polynomial 41, [72, 11, 62], ⟨12, true, (74309/250000)⟩⟩, ⟨.polynomial 42, [72, 11, 26], ⟨35, true, (234753/500000)⟩⟩, ⟨.polynomial 43, [73, 13, 7], ⟨13, true, (8709/25000)⟩⟩, ⟨.polynomial 23, [72, 6, 60], ⟨45, true, (343179/1000000)⟩⟩, ⟨.polynomial 48, [6, 12, 59], ⟨134, true, (213941/500000)⟩⟩]
def state26 : List Endpoint := [⟨134, true, (213941/500000)⟩, ⟨45, true, (343179/1000000)⟩, ⟨13, true, (8709/25000)⟩, ⟨35, true, (234753/500000)⟩, ⟨12, true, (74309/250000)⟩, ⟨24, true, (75967/200000)⟩, ⟨124, true, (11853/25000)⟩, ⟨347, true, (12149/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [17, 44], ⟨146, true, (80103/200000)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (74309/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [56, 11, 77, 79, 6, 19], ⟨16, true, (3477/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [56, 70, 0, 80, 25, 74, 3], ⟨346, true, (117597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [57, 71, 1, 81, 7, 15, 69], ⟨356, true, (63381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [58, 72, 2, 82, 24, 30, 18], ⟨367, true, (89639/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [59, 73, 3, 83, 24, 75, 18], ⟨368, true, (189551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [57, 0, 79, 83, 10, 31], ⟨56, true, (123753/1000000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (123753/1000000)⟩, ⟨368, true, (189551/1000000)⟩, ⟨367, true, (89639/500000)⟩, ⟨356, true, (63381/250000)⟩, ⟨346, true, (117597/500000)⟩, ⟨16, true, (3477/31250)⟩, ⟨15, true, (74309/250000)⟩, ⟨146, true, (80103/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 1, 80, 84, 82, 15, 66], ⟨467, true, (97603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 2, 81, 85, 7, 74, 65], ⟨156, true, (254467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [56, 72, 74, 17, 12, 27, 8], ⟨17, true, (171413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [57, 73, 75, 18, 21, 10, 1], ⟨167, true, (208841/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [51, 0, 3, 72, 83, 26, 82], ⟨237, true, (48509/500000)⟩⟩, ⟨.polynomial 29, [14, 54], ⟨58, true, (148489/500000)⟩⟩, ⟨.polynomial 1, [91, 11, 81], ⟨12, true, (18579/62500)⟩⟩, ⟨.polynomial 30, [91, 90, 11], ⟨34, true, (210597/500000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (210597/500000)⟩, ⟨12, true, (18579/62500)⟩, ⟨58, true, (148489/500000)⟩, ⟨237, true, (48509/500000)⟩, ⟨167, true, (208841/1000000)⟩, ⟨17, true, (171413/500000)⟩, ⟨156, true, (254467/1000000)⟩, ⟨467, true, (97603/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨34, true, (210597/500000)⟩, ⟨12, true, (18579/62500)⟩, ⟨58, true, (148489/500000)⟩, ⟨237, true, (48509/500000)⟩, ⟨17, true, (171413/500000)⟩, ⟨56, true, (123753/1000000)⟩, ⟨368, true, (189551/1000000)⟩, ⟨367, true, (89639/500000)⟩, ⟨356, true, (63381/250000)⟩, ⟨16, true, (3477/31250)⟩, ⟨134, true, (213941/500000)⟩, ⟨24, true, (75967/200000)⟩, ⟨124, true, (11853/25000)⟩, ⟨136, true, (36031/250000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 16, 21, 22, 26, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [52, 5, 8], ⟨35, true, (470277/1000000)⟩⟩, ⟨.polynomial 46, [53, 10, 14], ⟨13, true, (87097/250000)⟩⟩, ⟨.polynomial 32, [54, 51, 9], ⟨37, true, (182639/500000)⟩⟩, ⟨.polynomial 2, [55, 51, 9], ⟨38, true, (375551/1000000)⟩⟩, ⟨.polynomial 33, [54, 8, 40], ⟨14, true, (264413/500000)⟩⟩, ⟨.polynomial 34, [6, 56, 58, 0, 35], ⟨16, true, (55671/500000)⟩⟩, ⟨.polynomial 35, [5, 54, 58, 8, 32], ⟨56, true, (123969/1000000)⟩⟩, ⟨.polynomial 6, [54, 50, 53, 19, 22], ⟨123, true, (60349/500000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (60349/500000)⟩, ⟨56, true, (123969/1000000)⟩, ⟨16, true, (55671/500000)⟩, ⟨14, true, (264413/500000)⟩, ⟨38, true, (375551/1000000)⟩, ⟨37, true, (182639/500000)⟩, ⟨13, true, (87097/250000)⟩, ⟨35, true, (470277/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 49, [62, 22, 7, 53, 34], ⟨235, true, (1083/10000)⟩⟩, ⟨.polynomial 8, [7, 49, 6, 50, 37], ⟨137, true, (213841/1000000)⟩⟩, ⟨.polynomial 9, [8, 24, 6, 51, 38], ⟨138, true, (130673/500000)⟩⟩, ⟨.polynomial 37, [3, 62, 54, 11, 57, 6, 41], ⟨136, true, (72157/500000)⟩⟩, ⟨.polynomial 38, [12, 55, 22, 65, 7, 58, 39], ⟨246, true, (97081/500000)⟩⟩, ⟨.polynomial 16, [12, 49, 53, 8, 10, 52, 34], ⟨57, true, (3937/25000)⟩⟩, ⟨.polynomial 39, [12, 48, 3, 64, 10, 50, 37], ⟨347, true, (12169/100000)⟩⟩, ⟨.polynomial 47, [26, 44, 10], ⟨124, true, (237627/500000)⟩⟩]
def state30 : List Endpoint := [⟨124, true, (237627/500000)⟩, ⟨347, true, (12169/100000)⟩, ⟨57, true, (3937/25000)⟩, ⟨246, true, (97081/500000)⟩, ⟨136, true, (72157/500000)⟩, ⟨138, true, (130673/500000)⟩, ⟨137, true, (213841/1000000)⟩, ⟨235, true, (1083/10000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [69, 67, 3], ⟨24, true, (190081/500000)⟩⟩, ⟨.polynomial 41, [70, 11, 60], ⟨12, true, (148671/500000)⟩⟩, ⟨.polynomial 42, [70, 11, 26], ⟨35, true, (470493/1000000)⟩⟩, ⟨.polynomial 43, [71, 13, 7], ⟨13, true, (21791/62500)⟩⟩, ⟨.polynomial 23, [70, 6, 58], ⟨45, true, (8587/25000)⟩⟩, ⟨.polynomial 48, [6, 11, 57], ⟨134, true, (428531/1000000)⟩⟩, ⟨.polynomial 45, [17, 42], ⟨146, true, (100233/250000)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (148671/500000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (148671/500000)⟩, ⟨146, true, (100233/250000)⟩, ⟨134, true, (428531/1000000)⟩, ⟨45, true, (8587/25000)⟩, ⟨13, true, (21791/62500)⟩, ⟨35, true, (470493/1000000)⟩, ⟨12, true, (148671/500000)⟩, ⟨24, true, (190081/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [54, 11, 75, 77, 6, 19], ⟨16, true, (111353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [54, 68, 0, 78, 25, 72, 3], ⟨346, true, (235421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [55, 69, 1, 79, 7, 17, 67], ⟨356, true, (253851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [56, 70, 2, 80, 24, 30, 17], ⟨367, true, (2807/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [57, 71, 3, 81, 24, 73, 17], ⟨368, true, (189753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [55, 0, 77, 81, 10, 31], ⟨56, true, (31001/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 1, 78, 82, 80, 15, 64], ⟨467, true, (19527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 2, 79, 83, 7, 72, 63], ⟨156, true, (127273/500000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (127273/500000)⟩, ⟨467, true, (19527/200000)⟩, ⟨56, true, (31001/250000)⟩, ⟨368, true, (189753/1000000)⟩, ⟨367, true, (2807/15625)⟩, ⟨356, true, (253851/1000000)⟩, ⟨346, true, (235421/1000000)⟩, ⟨16, true, (111353/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [54, 70, 72, 17, 12, 27, 8], ⟨17, true, (68607/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [55, 71, 73, 18, 21, 10, 1], ⟨167, true, (104541/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [50, 0, 3, 70, 81, 26, 80], ⟨237, true, (19417/200000)⟩⟩, ⟨.polynomial 29, [14, 53], ⟨58, true, (297239/1000000)⟩⟩, ⟨.polynomial 1, [89, 11, 79], ⟨12, true, (297353/1000000)⟩⟩, ⟨.polynomial 30, [89, 88, 11], ⟨34, true, (421421/1000000)⟩⟩, ⟨.polynomial 31, [90, 8, 11], ⟨35, true, (94171/200000)⟩⟩, ⟨.polynomial 46, [91, 14, 27], ⟨13, true, (348667/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (348667/1000000)⟩, ⟨35, true, (94171/200000)⟩, ⟨34, true, (421421/1000000)⟩, ⟨12, true, (297353/1000000)⟩, ⟨58, true, (297239/1000000)⟩, ⟨237, true, (19417/200000)⟩, ⟨167, true, (104541/500000)⟩, ⟨17, true, (68607/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨13, true, (348667/1000000)⟩, ⟨35, true, (94171/200000)⟩, ⟨34, true, (421421/1000000)⟩, ⟨12, true, (297353/1000000)⟩, ⟨58, true, (297239/1000000)⟩, ⟨237, true, (19417/200000)⟩, ⟨17, true, (68607/200000)⟩, ⟨368, true, (189753/1000000)⟩, ⟨367, true, (2807/15625)⟩, ⟨356, true, (253851/1000000)⟩, ⟨134, true, (428531/1000000)⟩, ⟨24, true, (190081/500000)⟩, ⟨124, true, (237627/500000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 11, 12, 13, 18, 23, 24, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [51, 48, 8], ⟨37, true, (22853/62500)⟩⟩, ⟨.polynomial 2, [52, 48, 8], ⟨38, true, (375753/1000000)⟩⟩, ⟨.polynomial 33, [51, 8, 37], ⟨14, true, (105807/200000)⟩⟩, ⟨.polynomial 34, [6, 53, 55, 0, 32], ⟨16, true, (55691/500000)⟩⟩, ⟨.polynomial 35, [5, 51, 55, 8, 29], ⟨56, true, (24821/200000)⟩⟩, ⟨.polynomial 6, [51, 47, 50, 17, 19], ⟨123, true, (6047/50000)⟩⟩, ⟨.polynomial 49, [59, 19, 7, 50, 31], ⟨235, true, (108393/1000000)⟩⟩, ⟨.polynomial 8, [7, 46, 6, 47, 34], ⟨137, true, (4281/20000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (4281/20000)⟩, ⟨235, true, (108393/1000000)⟩, ⟨123, true, (6047/50000)⟩, ⟨56, true, (24821/200000)⟩, ⟨16, true, (55691/500000)⟩, ⟨14, true, (105807/200000)⟩, ⟨38, true, (375753/1000000)⟩, ⟨37, true, (22853/62500)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [8, 21, 6, 48, 35], ⟨138, true, (261507/1000000)⟩⟩, ⟨.polynomial 37, [3, 59, 51, 11, 54, 6, 38], ⟨136, true, (28881/200000)⟩⟩, ⟨.polynomial 38, [12, 52, 20, 62, 7, 55, 36], ⟨246, true, (97157/500000)⟩⟩, ⟨.polynomial 16, [12, 46, 50, 8, 10, 49, 31], ⟨57, true, (9851/62500)⟩⟩, ⟨.polynomial 39, [12, 45, 3, 61, 10, 47, 34], ⟨347, true, (121769/1000000)⟩⟩, ⟨.polynomial 47, [24, 41, 10], ⟨124, true, (47579/100000)⟩⟩, ⟨.polynomial 40, [66, 64, 3], ⟨24, true, (190157/500000)⟩⟩, ⟨.polynomial 41, [67, 11, 57], ⟨12, true, (148691/500000)⟩⟩]
def state35 : List Endpoint := [⟨12, true, (148691/500000)⟩, ⟨24, true, (190157/500000)⟩, ⟨124, true, (47579/100000)⟩, ⟨347, true, (121769/1000000)⟩, ⟨57, true, (9851/62500)⟩, ⟨246, true, (97157/500000)⟩, ⟨136, true, (28881/200000)⟩, ⟨138, true, (261507/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [67, 11, 25], ⟨35, true, (117739/250000)⟩⟩, ⟨.polynomial 43, [68, 13, 7], ⟨13, true, (348787/1000000)⟩⟩, ⟨.polynomial 23, [67, 6, 55], ⟨45, true, (5369/15625)⟩⟩, ⟨.polynomial 48, [6, 11, 54], ⟨134, true, (428819/1000000)⟩⟩, ⟨.polynomial 45, [17, 39], ⟨146, true, (40109/100000)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (148691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [51, 11, 72, 74, 6, 19], ⟨16, true, (55693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [51, 65, 0, 75, 25, 69, 3], ⟨346, true, (58883/250000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (58883/250000)⟩, ⟨16, true, (55693/500000)⟩, ⟨15, true, (148691/500000)⟩, ⟨146, true, (40109/100000)⟩, ⟨134, true, (428819/1000000)⟩, ⟨45, true, (5369/15625)⟩, ⟨13, true, (348787/1000000)⟩, ⟨35, true, (117739/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 66, 1, 76, 7, 17, 64], ⟨356, true, (254003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [53, 67, 2, 77, 24, 30, 17], ⟨367, true, (179811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [54, 68, 3, 78, 24, 70, 17], ⟨368, true, (189831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [52, 0, 74, 78, 10, 31], ⟨56, true, (124121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 1, 75, 79, 77, 15, 61], ⟨467, true, (6103/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [54, 2, 76, 80, 7, 69, 60], ⟨156, true, (15911/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [51, 67, 69, 17, 12, 27, 8], ⟨17, true, (343117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [52, 68, 70, 18, 21, 10, 1], ⟨167, true, (104593/500000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (104593/500000)⟩, ⟨17, true, (343117/1000000)⟩, ⟨156, true, (15911/62500)⟩, ⟨467, true, (6103/62500)⟩, ⟨56, true, (124121/1000000)⟩, ⟨368, true, (189831/1000000)⟩, ⟨367, true, (179811/1000000)⟩, ⟨356, true, (254003/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [47, 0, 3, 67, 78, 26, 77], ⟨237, true, (97121/1000000)⟩⟩, ⟨.polynomial 29, [14, 50], ⟨58, true, (297357/1000000)⟩⟩, ⟨.polynomial 1, [86, 11, 76], ⟨12, true, (148693/500000)⟩⟩, ⟨.polynomial 30, [86, 85, 11], ⟨34, true, (105383/250000)⟩⟩, ⟨.polynomial 31, [87, 8, 11], ⟨35, true, (117781/250000)⟩⟩, ⟨.polynomial 46, [88, 14, 27], ⟨13, true, (348791/1000000)⟩⟩, ⟨.polynomial 32, [89, 86, 12], ⟨37, true, (365811/1000000)⟩⟩, ⟨.polynomial 2, [90, 86, 12], ⟨38, true, (375831/1000000)⟩⟩]
def state38 : List Endpoint := [⟨38, true, (375831/1000000)⟩, ⟨37, true, (365811/1000000)⟩, ⟨13, true, (348791/1000000)⟩, ⟨35, true, (117781/250000)⟩, ⟨34, true, (105383/250000)⟩, ⟨12, true, (148693/500000)⟩, ⟨58, true, (297357/1000000)⟩, ⟨237, true, (97121/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨38, true, (375831/1000000)⟩, ⟨37, true, (365811/1000000)⟩, ⟨13, true, (348791/1000000)⟩, ⟨35, true, (117781/250000)⟩, ⟨34, true, (105383/250000)⟩, ⟨12, true, (148693/500000)⟩, ⟨58, true, (297357/1000000)⟩, ⟨237, true, (97121/1000000)⟩, ⟨17, true, (343117/1000000)⟩, ⟨356, true, (254003/1000000)⟩, ⟨15, true, (148691/500000)⟩, ⟨134, true, (428819/1000000)⟩, ⟨24, true, (190157/500000)⟩, ⟨124, true, (47579/100000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 18, 20, 25, 26, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [47, 8, 33], ⟨14, true, (529117/1000000)⟩⟩, ⟨.polynomial 34, [6, 49, 51, 0, 29], ⟨16, true, (55699/500000)⟩⟩, ⟨.polynomial 35, [5, 47, 51, 8, 26], ⟨56, true, (124167/1000000)⟩⟩, ⟨.polynomial 6, [47, 43, 46, 16, 18], ⟨123, true, (60527/500000)⟩⟩, ⟨.polynomial 49, [55, 18, 7, 46, 28], ⟨235, true, (108437/1000000)⟩⟩, ⟨.polynomial 8, [7, 42, 6, 43, 31], ⟨137, true, (107071/500000)⟩⟩, ⟨.polynomial 9, [8, 20, 6, 44, 32], ⟨138, true, (261573/1000000)⟩⟩, ⟨.polynomial 50, [17, 40, 15, 43, 29], ⟨157, true, (93007/1000000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (93007/1000000)⟩, ⟨138, true, (261573/1000000)⟩, ⟨137, true, (107071/500000)⟩, ⟨235, true, (108437/1000000)⟩, ⟨123, true, (60527/500000)⟩, ⟨56, true, (124167/1000000)⟩, ⟨16, true, (55699/500000)⟩, ⟨14, true, (529117/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [4, 56, 48, 12, 51, 7, 36], ⟨136, true, (72223/500000)⟩⟩, ⟨.polynomial 38, [13, 49, 20, 59, 8, 52, 34], ⟨246, true, (97191/500000)⟩⟩, ⟨.polynomial 16, [13, 43, 47, 9, 11, 46, 29], ⟨57, true, (39419/250000)⟩⟩, ⟨.polynomial 39, [13, 42, 4, 58, 11, 44, 32], ⟨347, true, (60901/500000)⟩⟩, ⟨.polynomial 47, [24, 39, 11], ⟨124, true, (59503/125000)⟩⟩, ⟨.polynomial 41, [63, 11, 53], ⟨12, true, (148699/500000)⟩⟩, ⟨.polynomial 42, [63, 11, 23], ⟨35, true, (47117/100000)⟩⟩, ⟨.polynomial 43, [64, 13, 6], ⟨13, true, (87211/250000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (87211/250000)⟩, ⟨35, true, (47117/100000)⟩, ⟨12, true, (148699/500000)⟩, ⟨124, true, (59503/125000)⟩, ⟨347, true, (60901/500000)⟩, ⟨57, true, (39419/250000)⟩, ⟨246, true, (97191/500000)⟩, ⟨136, true, (72223/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 23, [63, 5, 51], ⟨45, true, (85919/250000)⟩⟩, ⟨.polynomial 48, [5, 11, 50], ⟨134, true, (26809/62500)⟩⟩, ⟨.polynomial 51, [26, 34], ⟨79, true, (259601/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (148699/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [48, 10, 68, 70, 6, 19], ⟨16, true, (111399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [48, 61, 0, 71, 25, 65, 3], ⟨346, true, (117791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 62, 1, 72, 7, 17, 60], ⟨356, true, (10163/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [50, 63, 2, 73, 24, 30, 17], ⟨367, true, (89943/500000)⟩⟩]
def state41 : List Endpoint := [⟨367, true, (89943/500000)⟩, ⟨356, true, (10163/40000)⟩, ⟨346, true, (117791/500000)⟩, ⟨16, true, (111399/1000000)⟩, ⟨15, true, (148699/500000)⟩, ⟨79, true, (259601/1000000)⟩, ⟨134, true, (26809/62500)⟩, ⟨45, true, (85919/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [51, 64, 3, 74, 24, 66, 17], ⟨368, true, (189861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [50, 16, 4, 74, 14, 62, 17], ⟨567, true, (26789/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [50, 1, 71, 75, 11, 32], ⟨56, true, (4967/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 2, 72, 76, 74, 15, 58], ⟨467, true, (97653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [48, 63, 65, 16, 12, 27, 8], ⟨17, true, (6863/20000)⟩⟩, ⟨.polynomial 29, [12, 46], ⟨58, true, (297409/1000000)⟩⟩, ⟨.polynomial 1, [80, 9, 70], ⟨12, true, (297399/1000000)⟩⟩, ⟨.polynomial 30, [80, 79, 9], ⟨34, true, (210791/500000)⟩⟩]
def state42 : List Endpoint := [⟨34, true, (210791/500000)⟩, ⟨12, true, (297399/1000000)⟩, ⟨58, true, (297409/1000000)⟩, ⟨17, true, (6863/20000)⟩, ⟨467, true, (97653/1000000)⟩, ⟨56, true, (4967/40000)⟩, ⟨567, true, (26789/250000)⟩, ⟨368, true, (189861/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨34, true, (210791/500000)⟩, ⟨12, true, (297399/1000000)⟩, ⟨58, true, (297409/1000000)⟩, ⟨17, true, (6863/20000)⟩, ⟨467, true, (97653/1000000)⟩, ⟨56, true, (4967/40000)⟩, ⟨567, true, (26789/250000)⟩, ⟨368, true, (189861/1000000)⟩, ⟨367, true, (89943/500000)⟩, ⟨356, true, (10163/40000)⟩, ⟨16, true, (111399/1000000)⟩, ⟨79, true, (259601/1000000)⟩, ⟨134, true, (26809/62500)⟩, ⟨45, true, (85919/250000)⟩, ⟨124, true, (59503/125000)⟩, ⟨136, true, (72223/500000)⟩, ⟨358, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨347, false, (194791/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 23, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [49, 5, 9], ⟨35, true, (377/800)⟩⟩, ⟨.polynomial 46, [50, 11, 16], ⟨13, true, (69769/200000)⟩⟩, ⟨.polynomial 32, [51, 48, 10], ⟨37, true, (182943/500000)⟩⟩, ⟨.polynomial 2, [52, 48, 10], ⟨38, true, (375861/1000000)⟩⟩, ⟨.polynomial 33, [51, 7, 37], ⟨14, true, (10583/20000)⟩⟩, ⟨.polynomial 52, [52, 16, 35], ⟨49, true, (445601/1000000)⟩⟩, ⟨.polynomial 53, [41, 10, 12], ⟨456, true, (297809/1000000)⟩⟩, ⟨.polynomial 34, [8, 55, 57, 2, 35], ⟨16, true, (27851/250000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (27851/250000)⟩, ⟨456, true, (297809/1000000)⟩, ⟨49, true, (445601/1000000)⟩, ⟨14, true, (10583/20000)⟩, ⟨38, true, (375861/1000000)⟩, ⟨37, true, (182943/500000)⟩, ⟨13, true, (69769/200000)⟩, ⟨35, true, (377/800)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 35, [7, 53, 57, 10, 32], ⟨56, true, (31049/250000)⟩⟩, ⟨.polynomial 6, [53, 49, 52, 23, 26], ⟨123, true, (7569/62500)⟩⟩, ⟨.polynomial 49, [61, 26, 9, 52, 34], ⟨235, true, (108457/1000000)⟩⟩, ⟨.polynomial 8, [9, 48, 8, 49, 37], ⟨137, true, (26773/125000)⟩⟩, ⟨.polynomial 9, [10, 28, 8, 50, 38], ⟨138, true, (327/1250)⟩⟩, ⟨.polynomial 54, [13, 47, 26, 52, 34], ⟨48, true, (123647/1000000)⟩⟩, ⟨.polynomial 37, [4, 62, 54, 14, 57, 9, 42], ⟨136, true, (9029/62500)⟩⟩, ⟨.polynomial 38, [15, 55, 27, 65, 10, 58, 40], ⟨246, true, (194411/1000000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (194411/1000000)⟩, ⟨136, true, (9029/62500)⟩, ⟨48, true, (123647/1000000)⟩, ⟨138, true, (327/1250)⟩, ⟨137, true, (26773/125000)⟩, ⟨235, true, (108457/1000000)⟩, ⟨123, true, (7569/62500)⟩, ⟨56, true, (31049/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 55, [4, 66, 19, 59, 13, 56, 41], ⟨267, true, (32523/250000)⟩⟩, ⟨.polynomial 16, [16, 50, 54, 12, 14, 53, 37], ⟨57, true, (157703/1000000)⟩⟩, ⟨.polynomial 39, [16, 49, 5, 65, 14, 51, 40], ⟨347, true, (15227/125000)⟩⟩, ⟨.polynomial 41, [69, 11, 59], ⟨12, true, (74351/250000)⟩⟩, ⟨.polynomial 56, [70, 66, 3], ⟨27, true, (79023/250000)⟩⟩, ⟨.polynomial 42, [70, 12, 30], ⟨35, true, (471271/1000000)⟩⟩, ⟨.polynomial 43, [71, 14, 7], ⟨13, true, (87217/250000)⟩⟩, ⟨.polynomial 57, [4, 60, 58], ⟨345, true, (38477/125000)⟩⟩]
def state45 : List Endpoint := [⟨345, true, (38477/125000)⟩, ⟨13, true, (87217/250000)⟩, ⟨35, true, (471271/1000000)⟩, ⟨27, true, (79023/250000)⟩, ⟨12, true, (74351/250000)⟩, ⟨347, true, (15227/125000)⟩, ⟨57, true, (157703/1000000)⟩, ⟨267, true, (32523/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [17, 42], ⟨568, true, (225321/1000000)⟩⟩, ⟨.polynomial 26, [5], ⟨15, true, (74351/250000)⟩⟩, ⟨.polynomial 59, [2], ⟨135, false, (86523/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [55, 11, 75, 77, 7, 22], ⟨16, true, (22281/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,2, true⟩, [55, 68, 0, 78, 55], ⟨26, false, (114501/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [56, 69, 1, 79, 7, 18, 67], ⟨356, true, (63527/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [57, 70, 2, 80, 26, 72, 17], ⟨368, true, (94937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 1, 22, 80, 17, 70, 65], ⟨468, true, (25471/250000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (25471/250000)⟩, ⟨368, true, (94937/500000)⟩, ⟨356, true, (63527/250000)⟩, ⟨26, false, (114501/500000)⟩, ⟨16, true, (22281/200000)⟩, ⟨135, false, (86523/125000)⟩, ⟨15, true, (74351/250000)⟩, ⟨568, true, (225321/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨468, true, (25471/250000)⟩, ⟨368, true, (94937/500000)⟩, ⟨26, false, (114501/500000)⟩, ⟨16, true, (22281/200000)⟩, ⟨135, false, (86523/125000)⟩, ⟨15, true, (74351/250000)⟩, ⟨568, true, (225321/1000000)⟩, ⟨345, true, (38477/125000)⟩, ⟨13, true, (87217/250000)⟩, ⟨27, true, (79023/250000)⟩, ⟨12, true, (74351/250000)⟩, ⟨347, true, (15227/125000)⟩, ⟨57, true, (157703/1000000)⟩, ⟨136, true, (9029/62500)⟩, ⟨48, true, (123647/1000000)⟩, ⟨49, true, (445601/1000000)⟩, ⟨14, true, (10583/20000)⟩, ⟨38, true, (375861/1000000)⟩, ⟨37, true, (182943/500000)⟩, ⟨34, true, (210791/500000)⟩, ⟨347, false, (194791/500000)⟩, ⟨345, false, (31657/55000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 26, 27, 28, 29, 32, 51, 53, 55, 56, 61, 63, 64, 65, 67, 69, 71, 72, 73, 74, 75, 77, 79, 81, 83] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [23, 1, 35, 37, 36, 11, 25], ⟨467, true, (19531/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [23, 29, 13, 37, 36, 1, 7], ⟨678, true, (22573/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [23, 30, 31, 13, 10, 18, 7], ⟨17, true, (343163/1000000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (343163/1000000)⟩, ⟨678, true, (22573/200000)⟩, ⟨467, true, (19531/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-74351/250000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-375861/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-210791/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-87217/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-123647/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-445601/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[0]), ((-10583/20000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((86523/125000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((86523/125000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((114501/500000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-25471/250000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-22281/200000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-9029/62500),[])]
def factor19 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-79023/250000),[])]
def factor20 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-343163/1000000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-22573/200000),[])]
def factor23 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-19531/200000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-182943/500000),[])]
def factor29 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor36 : Polynomial := [(1,[4]),(-1,[3])]
def factor37 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation40
def factor40 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation41
def terms : SignedPoly := earSupportTerms (4,7,0,2,3) true (85849/62500)
end CoordinateRelation41
def factor41 : Polynomial := [((-492001/500000),[2, 3]), ((492001/500000),[1, 3]), ((85849/62500),[2, 9]), ((-85849/62500),[1, 9])]
def factor42 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (74351/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((74351/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (375861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((375861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (210791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((210791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (87217/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((87217/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (123647/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((123647/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (445601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((445601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (10583/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((10583/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (38477/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((38477/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (86523/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((86523/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (114501/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((114501/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (25471/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((25471/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (22281/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((22281/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (9029/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((9029/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (79023/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((79023/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (343163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((343163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (22573/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((22573/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (19531/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((19531/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (182943/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((182943/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation40.terms (by simpa [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 4 7 0 2 3 true (3049/10000) (2811/5000) (3049/10000) (85849/62500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨47, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (2811/5000) (79023/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (79023/250000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    have hU := hb (⟨347, false, (194791/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((194791/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,4)) :=
      Bracket.read_sound (b := (2,3,4)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,4)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((150733/500000),(69469/200000)), ((78993/200000),(6808/15625)), ((66271/100000),(703457/1000000)), ((691171/1000000),(1223/1600)), ((163463/250000),(687003/1000000)), ((691171/1000000),(170977/200000)), ((152321/1000000),(317151/1000000)), ((11113/50000),(354151/1000000)), ((136639/250000),(50837/62500)), ((247569/500000),(389731/500000)), ((966849/1000000),1), ((121/320),(453251/1000000)), ((73503/500000),(61963/125000)), ((415223/500000),1)]

def box0 : Box := [((31/251),(359793/1000000)), ((78993/200000),(31657/55000)), ((463311/1000000),(220/251)), ((125443/250000),(220/251)), ((23343/55000),(220/251)), ((640207/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((121/320),(31657/55000)), ((31/251),(31657/55000)), ((24633/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(359793/1000000)⟩, ⟨0,1,true,(78993/200000)⟩, ⟨0,5,true,(640207/1000000)⟩, ⟨1,11,true,(121/320)⟩, ⟨2,3,true,(26893/62500)⟩, ⟨3,2,true,(463311/1000000)⟩, ⟨4,3,true,(125443/250000)⟩, ⟨5,13,true,(24633/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(69469/200000)), ((78993/200000),(31657/55000)), ((27827/50000),(50837/62500)), ((587839/1000000),(220/251)), ((23343/55000),(220/251)), ((130531/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((170791/200000),1), ((121/320),(31657/55000)), ((31/251),(31657/55000)), ((24633/40000),1)]
def cutGroup1 : List Cut := [⟨6,0,false,(69469/200000)⟩, ⟨6,5,true,(130531/200000)⟩, ⟨7,2,true,(27827/50000)⟩, ⟨8,3,true,(106367/200000)⟩, ⟨8,10,true,(152417/200000)⟩, ⟨9,2,false,(50837/62500)⟩, ⟨9,3,true,(587839/1000000)⟩, ⟨9,10,true,(170791/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(69469/200000)), ((78993/200000),(31657/55000)), ((27827/50000),(50837/62500)), ((587839/1000000),(220/251)), ((23343/55000),(1223/1600)), ((130531/200000),(170977/200000)), ((31/251),(220/251)), ((11113/50000),(409267/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((170791/200000),1), ((121/320),(31657/55000)), ((31/251),(49663/100000)), ((415223/500000),1)]
def cutGroup2 : List Cut := [⟨10,4,false,(787291/1000000)⟩, ⟨11,4,false,(1223/1600)⟩, ⟨12,13,true,(177087/250000)⟩, ⟨13,5,false,(170977/200000)⟩, ⟨13,12,false,(49663/100000)⟩, ⟨13,13,true,(415223/500000)⟩, ⟨14,7,false,(409267/500000)⟩, ⟨15,7,true,(11113/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(69469/200000)), ((78993/200000),(31657/55000)), ((27827/50000),(50837/62500)), ((587839/1000000),(220/251)), ((23343/55000),(1223/1600)), ((130531/200000),(170977/200000)), ((152321/1000000),(216467/500000)), ((11113/50000),(517187/1000000)), ((469199/1000000),(50837/62500)), ((413671/1000000),(220/251)), ((170791/200000),1), ((121/320),(31657/55000)), ((31/251),(49663/100000)), ((415223/500000),1)]
def cutGroup3 : List Cut := [⟨16,6,false,(397783/500000)⟩, ⟨17,6,true,(152321/1000000)⟩, ⟨18,6,false,(216467/500000)⟩, ⟨18,7,false,(517187/1000000)⟩, ⟨19,9,true,(183789/500000)⟩, ⟨20,8,false,(50837/62500)⟩, ⟨21,8,true,(469199/1000000)⟩, ⟨22,9,true,(413671/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(69469/200000)), ((78993/200000),(31657/55000)), ((27827/50000),(50837/62500)), ((587839/1000000),(170977/200000)), ((23343/55000),(1223/1600)), ((130531/200000),(170977/200000)), ((152321/1000000),(317151/1000000)), ((11113/50000),(354151/1000000)), ((136639/250000),(50837/62500)), ((470289/1000000),(389731/500000)), ((170791/200000),1), ((121/320),(31657/55000)), ((31/251),(49663/100000)), ((415223/500000),1)]
def cutGroup4 : List Cut := [⟨23,9,true,(8357/20000)⟩, ⟨24,9,false,(389731/500000)⟩, ⟨25,7,false,(354151/1000000)⟩, ⟨26,6,false,(317151/1000000)⟩, ⟨27,8,true,(136639/250000)⟩, ⟨28,9,true,(449827/1000000)⟩, ⟨29,9,true,(470289/1000000)⟩, ⟨30,3,false,(170977/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((11113/50000),(69469/200000)), ((78993/200000),(545647/1000000)), ((66271/100000),(402467/500000)), ((163463/250000),(170977/200000)), ((95793/200000),(1223/1600)), ((130531/200000),(170977/200000)), ((152321/1000000),(317151/1000000)), ((11113/50000),(354151/1000000)), ((136639/250000),(50837/62500)), ((470289/1000000),(389731/500000)), ((170791/200000),1), ((121/320),(31657/55000)), ((73503/500000),(61963/125000)), ((415223/500000),1)]
def cutGroup5 : List Cut := [⟨31,0,true,(11113/50000)⟩, ⟨31,1,false,(545647/1000000)⟩, ⟨31,2,true,(66271/100000)⟩, ⟨32,2,false,(402467/500000)⟩, ⟨32,3,true,(163463/250000)⟩, ⟨33,12,false,(61963/125000)⟩, ⟨34,12,true,(73503/500000)⟩, ⟨35,4,true,(95793/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((11113/50000),(69469/200000)), ((78993/200000),(32083/62500)), ((66271/100000),(703457/1000000)), ((691171/1000000),(1223/1600)), ((163463/250000),(687003/1000000)), ((166717/250000),(170977/200000)), ((152321/1000000),(317151/1000000)), ((11113/50000),(354151/1000000)), ((136639/250000),(50837/62500)), ((470289/1000000),(389731/500000)), ((966849/1000000),1), ((121/320),(31657/55000)), ((73503/500000),(61963/125000)), ((415223/500000),1)]
def cutGroup6 : List Cut := [⟨36,3,false,(1223/1600)⟩, ⟨36,4,true,(163463/250000)⟩, ⟨37,1,false,(32083/62500)⟩, ⟨38,5,true,(166717/250000)⟩, ⟨39,2,false,(703457/1000000)⟩, ⟨39,3,true,(691171/1000000)⟩, ⟨39,4,false,(687003/1000000)⟩, ⟨39,10,true,(966849/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨39,11,false,(453251/1000000)⟩, ⟨40,5,true,(691171/1000000)⟩, ⟨41,9,true,(247569/500000)⟩, ⟨42,0,true,(150733/500000)⟩, ⟨42,1,false,(6808/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hCFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact coordinate_false p hs hstate47

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppppm
