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

/-! The scalar contradiction of the AB/EF route BoundsRmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmppmm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,8,9) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C8

namespace C9
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C8.terms (by
      have h := p.upper_area.1
      norm_num [C8.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 3 8 4 5 0 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C22.terms (by
      have h := p.upper_area.2
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [45, 30, 43, 31, 2], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [43, 23, 42, 24, 1], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 2, [60, 26, 55, 33, 5], ⟨14, true, (66921/500000)⟩⟩, ⟨.polynomial 3, [61, 22, 51, 31, 4], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [45, 23, 40, 28, 9], ⟨149, true, (17471/125000)⟩⟩, ⟨.polynomial 5, [36, 38, 0, 49, 34, 43, 6], ⟨246, true, (99341/1000000)⟩⟩, ⟨.polynomial 6, [4, 45, 29], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 7, [66, 17], ⟨58, true, (185623/1000000)⟩⟩]
def state0 : List Endpoint := [⟨58, true, (185623/1000000)⟩, ⟨245, true, (59931/200000)⟩, ⟨246, true, (99341/1000000)⟩, ⟨149, true, (17471/125000)⟩, ⟨15, true, (11851/125000)⟩, ⟨14, true, (66921/500000)⟩, ⟨247, true, (22731/200000)⟩, ⟨234, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [32], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, true⟩, [24, 3, 64, 70, 18, 17], ⟨456, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [25, 4, 65, 71, 58, 46, 5], ⟨169, true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [24, 45, 58, 72, 65, 9, 32], ⟨467, true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [25, 46, 59, 73, 61, 49, 28], ⟨167, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [25, 46, 59, 74, 69, 56, 38], ⟨368, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [24, 0, 61, 71, 73, 6], ⟨56, true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [24, 38, 67, 69, 30, 29], ⟨27, false, (597/1000)⟩⟩]
def state1 : List Endpoint := [⟨27, false, (597/1000)⟩, ⟨56, true, (98567/1000000)⟩, ⟨368, true, (123053/1000000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨467, true, (96337/1000000)⟩, ⟨169, true, (124373/1000000)⟩, ⟨456, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [25, 39, 68, 70, 72, 46, 43], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [25, 40, 56, 15, 53, 12, 36], ⟨179, true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 38, 40, 41, 73, 3, 68], ⟨67, true, (93899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [19, 39, 41, 42, 12, 60], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [10, 38, 8, 43, 17, 16, 70], ⟨17, true, (49827/500000)⟩⟩, ⟨.polynomial 9, [49, 23], ⟨158, true, (197491/1000000)⟩⟩, ⟨.polynomial 10, [79, 69, 8], ⟨38, true, (309053/1000000)⟩⟩, ⟨.polynomial 11, [3, 62, 46], ⟨245, true, (18937/62500)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (18937/62500)⟩, ⟨38, true, (309053/1000000)⟩, ⟨158, true, (197491/1000000)⟩, ⟨17, true, (49827/500000)⟩, ⟨247, true, (1828/15625)⟩, ⟨67, true, (93899/1000000)⟩, ⟨179, true, (124373/1000000)⟩, ⟨378, true, (118069/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 12, [62, 59, 11], ⟨127, true, (309053/1000000)⟩⟩, ⟨.polynomial 13, [63, 58, 14], ⟨129, true, (310373/1000000)⟩⟩, ⟨.polynomial 1, [2, 48, 67, 49, 26], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 2, [85, 51, 23, 58, 30], ⟨14, true, (134717/1000000)⟩⟩, ⟨.polynomial 4, [69, 47, 2, 52, 33], ⟨149, true, (150197/1000000)⟩⟩, ⟨.polynomial 14, [61, 79, 53, 86, 57, 84, 20], ⟨56, true, (53331/500000)⟩⟩, ⟨.polynomial 15, [71, 47, 1, 69, 4, 53, 36], ⟨157, true, (93901/1000000)⟩⟩, ⟨.polynomial 6, [4, 70, 54], ⟨245, true, (303531/1000000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (303531/1000000)⟩, ⟨157, true, (93901/1000000)⟩, ⟨56, true, (53331/500000)⟩, ⟨149, true, (150197/1000000)⟩, ⟨14, true, (134717/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨129, true, (310373/1000000)⟩, ⟨127, true, (309053/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨245, true, (303531/1000000)⟩, ⟨157, true, (93901/1000000)⟩, ⟨56, true, (53331/500000)⟩, ⟨149, true, (150197/1000000)⟩, ⟨14, true, (134717/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨129, true, (310373/1000000)⟩, ⟨127, true, (309053/1000000)⟩, ⟨38, true, (309053/1000000)⟩, ⟨158, true, (197491/1000000)⟩, ⟨17, true, (49827/500000)⟩, ⟨67, true, (93899/1000000)⟩, ⟨179, true, (124373/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨456, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨234, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 22, 28, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 48, 49, 51, 53, 54, 55, 58, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 77, 79, 80, 82, 83, 84, 86, 87, 89, 90, 92, 93, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 16, [34, 33, 1], ⟨145, true, (279901/1000000)⟩⟩, ⟨.polynomial 8, [0], ⟨134, false, (720099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [16, 45, 13, 62, 10, 50, 15], ⟨368, true, (130561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [17, 46, 14, 63, 54, 9, 15], ⟨169, true, (33019/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [32, 46, 54, 64, 59, 9, 36], ⟨467, true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [33, 47, 55, 65, 15, 12, 34], ⟨167, true, (16123/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [32, 3, 56, 63, 22, 43, 15], ⟨156, true, (10291/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [32, 41, 61, 62, 15, 45, 43], ⟨378, true, (3053/25000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (3053/25000)⟩, ⟨156, true, (10291/62500)⟩, ⟨167, true, (16123/125000)⟩, ⟨467, true, (96963/1000000)⟩, ⟨169, true, (33019/250000)⟩, ⟨368, true, (130561/1000000)⟩, ⟨134, false, (720099/1000000)⟩, ⟨145, true, (279901/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [32, 42, 53, 13, 14, 11, 39], ⟨179, true, (130007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [29, 5, 50, 53, 54, 10, 39], ⟨567, true, (18629/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 11, 43, 44, 66, 12, 62], ⟨67, true, (95207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [29, 12, 44, 45, 11, 58], ⟨247, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [27, 2, 7, 46, 16, 28, 64], ⟨17, true, (49901/500000)⟩⟩, ⟨.polynomial 17, [21, 40], ⟨358, true, (49573/500000)⟩⟩, ⟨.polynomial 10, [71, 64, 11], ⟨38, true, (316561/1000000)⟩⟩, ⟨.polynomial 11, [3, 60, 49], ⟨245, true, (151809/500000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (151809/500000)⟩, ⟨38, true, (316561/1000000)⟩, ⟨358, true, (49573/500000)⟩, ⟨17, true, (49901/500000)⟩, ⟨247, true, (58809/500000)⟩, ⟨67, true, (95207/1000000)⟩, ⟨567, true, (18629/200000)⟩, ⟨179, true, (130007/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 18, [62, 60, 9], ⟨125, true, (5479/15625)⟩⟩, ⟨.polynomial 12, [61, 60, 11], ⟨127, true, (39373/125000)⟩⟩, ⟨.polynomial 13, [62, 59, 14], ⟨129, true, (79519/250000)⟩⟩, ⟨.polynomial 1, [3, 52, 66, 53, 37], ⟨247, true, (1838/15625)⟩⟩, ⟨.polynomial 2, [78, 19, 36, 59, 39], ⟨14, true, (33751/250000)⟩⟩, ⟨.polynomial 4, [68, 52, 2, 20, 42], ⟨149, true, (153099/1000000)⟩⟩, ⟨.polynomial 14, [62, 74, 21, 79, 59, 78, 20], ⟨56, true, (3341/31250)⟩⟩, ⟨.polynomial 15, [70, 53, 1, 68, 4, 57, 45], ⟨157, true, (47513/500000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (47513/500000)⟩, ⟨56, true, (3341/31250)⟩, ⟨149, true, (153099/1000000)⟩, ⟨14, true, (33751/250000)⟩, ⟨247, true, (1838/15625)⟩, ⟨129, true, (79519/250000)⟩, ⟨127, true, (39373/125000)⟩, ⟨125, true, (5479/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [4, 69, 58], ⟨245, true, (18977/62500)⟩⟩, ⟨.polynomial 16, [59, 58, 1], ⟨145, true, (140513/500000)⟩⟩, ⟨.polynomial 8, [0], ⟨134, false, (359487/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [41, 70, 16, 87, 12, 75, 19], ⟨368, true, (66181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [42, 71, 17, 88, 79, 9, 19], ⟨169, true, (134659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 71, 79, 89, 84, 9, 61], ⟨467, true, (96979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [58, 72, 80, 90, 17, 12, 59], ⟨167, true, (64983/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [56, 65, 85, 86, 16, 69, 17], ⟨378, true, (3099/25000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (3099/25000)⟩, ⟨167, true, (64983/500000)⟩, ⟨467, true, (96979/1000000)⟩, ⟨169, true, (134659/1000000)⟩, ⟨368, true, (66181/500000)⟩, ⟨134, false, (359487/500000)⟩, ⟨145, true, (140513/500000)⟩, ⟨245, true, (18977/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨378, true, (3099/25000)⟩, ⟨167, true, (64983/500000)⟩, ⟨467, true, (96979/1000000)⟩, ⟨169, true, (134659/1000000)⟩, ⟨368, true, (66181/500000)⟩, ⟨134, false, (359487/500000)⟩, ⟨145, true, (140513/500000)⟩, ⟨245, true, (18977/62500)⟩, ⟨157, true, (47513/500000)⟩, ⟨56, true, (3341/31250)⟩, ⟨149, true, (153099/1000000)⟩, ⟨14, true, (33751/250000)⟩, ⟨247, true, (1838/15625)⟩, ⟨129, true, (79519/250000)⟩, ⟨125, true, (5479/15625)⟩, ⟨38, true, (316561/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨456, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨234, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [26, 36, 46, 12, 13, 10, 33], ⟨179, true, (32859/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [23, 4, 43, 46, 47, 9, 33], ⟨567, true, (93327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 10, 37, 38, 58, 11, 54], ⟨67, true, (95247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [23, 11, 38, 39, 10, 50], ⟨247, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [21, 2, 6, 40, 15, 22, 56], ⟨17, true, (4993/50000)⟩⟩, ⟨.polynomial 17, [20, 34], ⟨358, true, (20311/200000)⟩⟩, ⟨.polynomial 10, [63, 56, 10], ⟨38, true, (159181/500000)⟩⟩, ⟨.polynomial 11, [3, 53, 43], ⟨245, true, (60727/200000)⟩⟩]
def state8 : List Endpoint := [⟨245, true, (60727/200000)⟩, ⟨38, true, (159181/500000)⟩, ⟨358, true, (20311/200000)⟩, ⟨17, true, (4993/50000)⟩, ⟨247, true, (23527/200000)⟩, ⟨67, true, (95247/1000000)⟩, ⟨567, true, (93327/1000000)⟩, ⟨179, true, (32859/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [53, 52, 9], ⟨127, true, (157983/500000)⟩⟩, ⟨.polynomial 13, [54, 51, 12], ⟨129, true, (320659/1000000)⟩⟩, ⟨.polynomial 19, [29, 24, 59, 2, 35], ⟨235, true, (6729/50000)⟩⟩, ⟨.polynomial 2, [69, 17, 29, 51, 32], ⟨14, true, (67681/500000)⟩⟩, ⟨.polynomial 4, [59, 45, 2, 18, 35], ⟨149, true, (15439/100000)⟩⟩, ⟨.polynomial 14, [54, 65, 19, 70, 51, 69, 18], ⟨56, true, (4289/40000)⟩⟩, ⟨.polynomial 15, [61, 46, 1, 60, 4, 50, 38], ⟨157, true, (95437/1000000)⟩⟩, ⟨.polynomial 16, [51, 50, 0], ⟨145, true, (281437/1000000)⟩⟩]
def state9 : List Endpoint := [⟨145, true, (281437/1000000)⟩, ⟨157, true, (95437/1000000)⟩, ⟨56, true, (4289/40000)⟩, ⟨149, true, (15439/100000)⟩, ⟨14, true, (67681/500000)⟩, ⟨235, true, (6729/50000)⟩, ⟨129, true, (320659/1000000)⟩, ⟨127, true, (157983/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [0], ⟨134, false, (718563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [33, 61, 14, 77, 10, 65, 17], ⟨368, true, (132929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [34, 62, 15, 78, 69, 8, 17], ⟨169, true, (33827/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 62, 69, 79, 74, 15, 53], ⟨467, true, (4849/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [50, 63, 70, 80, 15, 11, 51], ⟨167, true, (65067/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [49, 3, 71, 78, 50, 15], ⟨356, false, (288423/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [49, 58, 76, 77, 15, 61, 16], ⟨378, true, (124527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [49, 59, 69, 19, 13, 10, 56], ⟨179, true, (65979/500000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (65979/500000)⟩, ⟨378, true, (124527/1000000)⟩, ⟨356, false, (288423/500000)⟩, ⟨167, true, (65067/500000)⟩, ⟨467, true, (4849/50000)⟩, ⟨169, true, (33827/250000)⟩, ⟨368, true, (132929/1000000)⟩, ⟨134, false, (718563/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 5, 66, 69, 70, 9, 56], ⟨567, true, (93393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 10, 60, 61, 81, 11, 77], ⟨67, true, (47649/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [46, 11, 61, 62, 45, 15, 75], ⟨237, true, (26199/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [44, 2, 7, 63, 15, 45, 79], ⟨17, true, (1249/12500)⟩⟩, ⟨.polynomial 17, [21, 57], ⟨358, true, (102133/1000000)⟩⟩, ⟨.polynomial 10, [86, 79, 11], ⟨38, true, (318929/1000000)⟩⟩, ⟨.polynomial 12, [75, 74, 9], ⟨127, true, (158067/500000)⟩⟩, ⟨.polynomial 13, [76, 73, 12], ⟨129, true, (80327/250000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (80327/250000)⟩, ⟨127, true, (158067/500000)⟩, ⟨38, true, (318929/1000000)⟩, ⟨358, true, (102133/1000000)⟩, ⟨17, true, (1249/12500)⟩, ⟨237, true, (26199/200000)⟩, ⟨67, true, (47649/500000)⟩, ⟨567, true, (93393/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨129, true, (80327/250000)⟩, ⟨127, true, (158067/500000)⟩, ⟨38, true, (318929/1000000)⟩, ⟨358, true, (102133/1000000)⟩, ⟨17, true, (1249/12500)⟩, ⟨237, true, (26199/200000)⟩, ⟨67, true, (47649/500000)⟩, ⟨567, true, (93393/1000000)⟩, ⟨179, true, (65979/500000)⟩, ⟨378, true, (124527/1000000)⟩, ⟨356, false, (288423/500000)⟩, ⟨467, true, (4849/50000)⟩, ⟨134, false, (718563/1000000)⟩, ⟨145, true, (281437/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨456, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 24, 28, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [33, 11, 7], ⟨456, true, (283373/1000000)⟩⟩, ⟨.polynomial 2, [56, 14, 19, 38, 21], ⟨14, true, (135493/1000000)⟩⟩, ⟨.polynomial 4, [46, 33, 2, 15, 24], ⟨149, true, (30953/200000)⟩⟩, ⟨.polynomial 14, [41, 52, 16, 57, 38, 56, 15], ⟨56, true, (5367/50000)⟩⟩, ⟨.polynomial 15, [48, 34, 1, 47, 4, 37, 27], ⟨157, true, (47773/500000)⟩⟩, ⟨.polynomial 16, [38, 37, 0], ⟨145, true, (140773/500000)⟩⟩, ⟨.polynomial 21, [5, 16], ⟨345, true, (24717/200000)⟩⟩, ⟨.polynomial 8, [1], ⟨134, false, (359227/500000)⟩⟩]
def state12 : List Endpoint := [⟨134, false, (359227/500000)⟩, ⟨345, true, (24717/200000)⟩, ⟨145, true, (140773/500000)⟩, ⟨157, true, (47773/500000)⟩, ⟨56, true, (5367/50000)⟩, ⟨149, true, (30953/200000)⟩, ⟨14, true, (135493/1000000)⟩, ⟨456, true, (283373/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [1], ⟨135, false, (175283/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [25, 50, 15, 66, 11, 54, 18], ⟨368, true, (66553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [26, 51, 16, 67, 58, 10, 18], ⟨169, true, (135513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [39, 51, 58, 68, 15, 12, 40], ⟨167, true, (130171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [38, 2, 59, 66, 39, 15], ⟨356, false, (36047/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 46, 64, 65, 15, 49, 16], ⟨378, true, (62341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [38, 47, 57, 29, 14, 11, 45], ⟨179, true, (2064/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [36, 4, 54, 57, 58, 10, 45], ⟨567, true, (93411/1000000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (93411/1000000)⟩, ⟨179, true, (2064/15625)⟩, ⟨378, true, (62341/500000)⟩, ⟨356, false, (36047/62500)⟩, ⟨167, true, (130171/1000000)⟩, ⟨169, true, (135513/1000000)⟩, ⟨368, true, (66553/500000)⟩, ⟨135, false, (175283/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 11, 48, 49, 69, 12, 65], ⟨67, true, (23829/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [34, 1, 28, 50, 15, 35, 66], ⟨17, true, (49971/500000)⟩⟩, ⟨.polynomial 17, [20, 45], ⟨358, true, (20463/200000)⟩⟩, ⟨.polynomial 10, [73, 66, 9], ⟨38, true, (159553/500000)⟩⟩, ⟨.polynomial 12, [62, 61, 8], ⟨127, true, (316171/1000000)⟩⟩, ⟨.polynomial 13, [63, 60, 10], ⟨129, true, (321513/1000000)⟩⟩, ⟨.polynomial 20, [55, 33, 6], ⟨456, true, (283391/1000000)⟩⟩, ⟨.polynomial 2, [78, 17, 41, 60, 14], ⟨14, true, (6777/50000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (6777/50000)⟩, ⟨456, true, (283391/1000000)⟩, ⟨129, true, (321513/1000000)⟩, ⟨127, true, (316171/1000000)⟩, ⟨38, true, (159553/500000)⟩, ⟨358, true, (20463/200000)⟩, ⟨17, true, (49971/500000)⟩, ⟨67, true, (23829/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [68, 55, 2, 18, 46], ⟨149, true, (1239/8000)⟩⟩, ⟨.polynomial 14, [18, 74, 19, 79, 60, 78, 17], ⟨56, true, (5369/50000)⟩⟩, ⟨.polynomial 15, [70, 56, 1, 69, 4, 59, 49], ⟨157, true, (95579/1000000)⟩⟩, ⟨.polynomial 16, [60, 59, 0], ⟨145, true, (281579/1000000)⟩⟩, ⟨.polynomial 21, [5, 15], ⟨345, true, (123619/1000000)⟩⟩, ⟨.polynomial 8, [1], ⟨134, false, (718421/1000000)⟩⟩, ⟨.polynomial 22, [1], ⟨135, false, (876381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [47, 72, 14, 88, 11, 76, 17], ⟨368, true, (133157/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (133157/1000000)⟩, ⟨135, false, (876381/1000000)⟩, ⟨134, false, (718421/1000000)⟩, ⟨345, true, (123619/1000000)⟩, ⟨145, true, (281579/1000000)⟩, ⟨157, true, (95579/1000000)⟩, ⟨56, true, (5369/50000)⟩, ⟨149, true, (1239/8000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨368, true, (133157/1000000)⟩, ⟨135, false, (876381/1000000)⟩, ⟨134, false, (718421/1000000)⟩, ⟨345, true, (123619/1000000)⟩, ⟨145, true, (281579/1000000)⟩, ⟨157, true, (95579/1000000)⟩, ⟨56, true, (5369/50000)⟩, ⟨149, true, (1239/8000)⟩, ⟨14, true, (6777/50000)⟩, ⟨129, true, (321513/1000000)⟩, ⟨127, true, (316171/1000000)⟩, ⟨358, true, (20463/200000)⟩, ⟨17, true, (49971/500000)⟩, ⟨67, true, (23829/250000)⟩, ⟨179, true, (2064/15625)⟩, ⟨237, true, (26199/200000)⟩, ⟨467, true, (4849/50000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨456, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 37, 43, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [19, 41, 13, 55, 48, 9, 14], ⟨169, true, (67787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [30, 41, 48, 56, 13, 11, 31], ⟨167, true, (6509/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [29, 2, 49, 54, 30, 13], ⟨356, false, (576723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [29, 37, 46, 21, 12, 10, 35], ⟨179, true, (132139/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [27, 3, 43, 46, 47, 9, 35], ⟨567, true, (11677/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 10, 38, 39, 56, 11, 54], ⟨67, true, (95323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [26, 1, 22, 40, 14, 27, 55], ⟨17, true, (1999/20000)⟩⟩, ⟨.polynomial 12, [49, 48, 5], ⟨127, true, (15809/50000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (15809/50000)⟩, ⟨17, true, (1999/20000)⟩, ⟨67, true, (95323/1000000)⟩, ⟨567, true, (11677/125000)⟩, ⟨179, true, (132139/1000000)⟩, ⟨356, false, (576723/1000000)⟩, ⟨167, true, (6509/50000)⟩, ⟨169, true, (67787/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [50, 47, 7], ⟨129, true, (160787/500000)⟩⟩, ⟨.polynomial 20, [43, 25, 4], ⟨456, true, (70849/250000)⟩⟩, ⟨.polynomial 2, [63, 14, 31, 48, 11], ⟨14, true, (33889/250000)⟩⟩, ⟨.polynomial 4, [55, 43, 2, 15, 35], ⟨149, true, (38727/250000)⟩⟩, ⟨.polynomial 14, [15, 61, 16, 64, 48, 63, 14], ⟨56, true, (53697/500000)⟩⟩, ⟨.polynomial 23, [30, 61, 17, 67, 57, 63, 37], ⟨49, true, (174269/1000000)⟩⟩, ⟨.polynomial 15, [58, 45, 2, 57, 5, 48, 39], ⟨157, true, (95589/1000000)⟩⟩, ⟨.polynomial 16, [49, 48, 0], ⟨145, true, (281589/1000000)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (281589/1000000)⟩, ⟨157, true, (95589/1000000)⟩, ⟨49, true, (174269/1000000)⟩, ⟨56, true, (53697/500000)⟩, ⟨149, true, (38727/250000)⟩, ⟨14, true, (33889/250000)⟩, ⟨456, true, (70849/250000)⟩, ⟨129, true, (160787/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [6, 13], ⟨345, true, (123629/1000000)⟩⟩, ⟨.polynomial 8, [1], ⟨134, false, (718411/1000000)⟩⟩, ⟨.polynomial 22, [1], ⟨135, false, (876371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [38, 60, 13, 74, 67, 10, 15], ⟨169, true, (135593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [49, 60, 67, 75, 13, 12, 50], ⟨167, true, (130183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [47, 55, 64, 39, 75, 7, 71], ⟨79, true, (129023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [48, 56, 65, 40, 13, 10, 54], ⟨179, true, (132151/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 3, 62, 65, 66, 8, 54], ⟨567, true, (46709/500000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (46709/500000)⟩, ⟨179, true, (132151/1000000)⟩, ⟨79, true, (129023/1000000)⟩, ⟨167, true, (130183/1000000)⟩, ⟨169, true, (135593/1000000)⟩, ⟨135, false, (876371/1000000)⟩, ⟨134, false, (718411/1000000)⟩, ⟨345, true, (123629/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨567, true, (46709/500000)⟩, ⟨179, true, (132151/1000000)⟩, ⟨79, true, (129023/1000000)⟩, ⟨167, true, (130183/1000000)⟩, ⟨169, true, (135593/1000000)⟩, ⟨135, false, (876371/1000000)⟩, ⟨134, false, (718411/1000000)⟩, ⟨345, true, (123629/1000000)⟩, ⟨145, true, (281589/1000000)⟩, ⟨157, true, (95589/1000000)⟩, ⟨56, true, (53697/500000)⟩, ⟨14, true, (33889/250000)⟩, ⟨237, true, (26199/200000)⟩, ⟨467, true, (4849/50000)⟩, ⟨247, true, (23527/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨456, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 9, 26, 27, 43, 10, 42], ⟨67, true, (3813/40000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 1, 14, 28, 12, 18, 43], ⟨17, true, (6247/62500)⟩⟩, ⟨.polynomial 12, [37, 36, 5], ⟨127, true, (316183/1000000)⟩⟩, ⟨.polynomial 13, [38, 35, 7], ⟨129, true, (321593/1000000)⟩⟩, ⟨.polynomial 2, [49, 12, 21, 35, 9], ⟨14, true, (3389/25000)⟩⟩, ⟨.polynomial 4, [42, 30, 1, 13, 24], ⟨149, true, (77459/500000)⟩⟩, ⟨.polynomial 14, [13, 48, 14, 50, 35, 49, 12], ⟨56, true, (53699/500000)⟩⟩, ⟨.polynomial 15, [44, 31, 1, 43, 3, 34, 27], ⟨157, true, (11949/125000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (11949/125000)⟩, ⟨56, true, (53699/500000)⟩, ⟨149, true, (77459/500000)⟩, ⟨14, true, (3389/25000)⟩, ⟨129, true, (321593/1000000)⟩, ⟨127, true, (316183/1000000)⟩, ⟨17, true, (6247/62500)⟩, ⟨67, true, (3813/40000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [35, 34, 0], ⟨145, true, (35199/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [24, 43, 8, 55, 50, 5, 10], ⟨169, true, (135599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [32, 43, 50, 56, 8, 7, 33], ⟨167, true, (16273/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [32, 38, 47, 25, 7, 5, 36], ⟨179, true, (26431/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 4, 38, 39, 55, 5, 54], ⟨67, true, (47663/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [29, 13, 26, 40, 8, 30, 55], ⟨17, true, (99953/1000000)⟩⟩, ⟨.polynomial 12, [49, 48, 3], ⟨127, true, (39523/125000)⟩⟩, ⟨.polynomial 13, [50, 47, 5], ⟨129, true, (321599/1000000)⟩⟩]
def state20 : List Endpoint := [⟨129, true, (321599/1000000)⟩, ⟨127, true, (39523/125000)⟩, ⟨17, true, (99953/1000000)⟩, ⟨67, true, (47663/500000)⟩, ⟨179, true, (26431/200000)⟩, ⟨167, true, (16273/125000)⟩, ⟨169, true, (135599/1000000)⟩, ⟨145, true, (35199/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨129, true, (321599/1000000)⟩, ⟨127, true, (39523/125000)⟩, ⟨17, true, (99953/1000000)⟩, ⟨67, true, (47663/500000)⟩, ⟨179, true, (26431/200000)⟩, ⟨145, true, (35199/125000)⟩, ⟨79, true, (129023/1000000)⟩, ⟨237, true, (26199/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 7, 18, 28, 31, 35, 36, 40, 41, 42, 43, 44, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [21, 12, 0, 5, 9], ⟨149, true, (154921/1000000)⟩⟩, ⟨.polynomial 15, [22, 12, 0, 21, 1, 15, 11], ⟨157, true, (95593/1000000)⟩⟩, ⟨.polynomial 16, [16, 15, 0], ⟨145, true, (281593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [11, 21, 6, 31, 28, 3, 7], ⟨169, true, (135601/1000000)⟩⟩, ⟨.polynomial 13, [23, 21, 0], ⟨129, true, (321601/1000000)⟩⟩, ⟨.polynomial 4, [26, 17, 0, 2, 14], ⟨149, true, (154923/1000000)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (154923/1000000)⟩, ⟨129, true, (321601/1000000)⟩, ⟨169, true, (135601/1000000)⟩, ⟨145, true, (281593/1000000)⟩, ⟨157, true, (95593/1000000)⟩, ⟨149, true, (154921/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-154923/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-26199/200000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-99953/1000000),[])]
def factor8 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-39523/125000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-129023/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6]), (-1,[1])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation16
def factor16 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor18 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-321601/1000000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[0])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor28 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (154923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((154923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (26199/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((26199/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (99953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((99953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (39523/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((39523/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (129023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((129023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨129, true, (321601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((321601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((189373/1000000),(545799/1000000)), ((134273/1000000),(80829/200000)), ((138639/250000),(8727/10000)), ((6714/15625),(213877/250000)), ((57363/125000),(8727/10000)), ((33977/62500),(213877/250000)), ((4227/25000),(80829/200000)), ((189373/1000000),(465571/1000000)), ((219449/500000),(220/251)), ((532119/1000000),(220/251)), ((358307/500000),1), ((6269/50000),(31657/55000)), ((114533/500000),(31657/55000)), ((764403/1000000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((31/251),(161721/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((39161/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,1,false,(558181/1000000)⟩, ⟨1,2,true,(441819/1000000)⟩, ⟨2,10,true,(39161/62500)⟩, ⟨3,13,true,(293363/500000)⟩, ⟨4,13,true,(39161/62500)⟩, ⟨5,6,false,(161721/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((40619/250000),(7398/15625)), ((31/251),(238219/500000)), ((33297/200000),(220/251)), ((519567/1000000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((39161/62500),1)]
def cutGroup1 : List Cut := [⟨5,7,false,(161721/250000)⟩, ⟨6,9,true,(86983/500000)⟩, ⟨7,8,true,(132741/1000000)⟩, ⟨8,9,true,(519567/1000000)⟩, ⟨9,7,false,(238219/500000)⟩, ⟨10,6,true,(40619/250000)⟩, ⟨11,6,false,(7398/15625)⟩, ⟨12,8,true,(33297/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((31/251),(7398/15625)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((40619/250000),(7398/15625)), ((31/251),(238219/500000)), ((412063/1000000),(220/251)), ((519567/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((23343/125000),(31657/55000)), ((39161/62500),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(50753/250000)⟩, ⟨14,8,true,(7457/20000)⟩, ⟨15,1,false,(7398/15625)⟩, ⟨16,2,true,(529671/1000000)⟩, ⟨16,5,true,(529671/1000000)⟩, ⟨17,8,true,(412063/1000000)⟩, ⟨18,12,true,(23343/125000)⟩, ⟨2,10,true,(702049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(558181/1000000)), ((31/251),(7398/15625)), ((529671/1000000),(220/251)), ((23343/55000),(865169/1000000)), ((23343/55000),(220/251)), ((529671/1000000),(865169/1000000)), ((163417/1000000),(428813/1000000)), ((81447/500000),(23671/50000)), ((412063/1000000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((23343/125000),(31657/55000)), ((367991/500000),1)]
def cutGroup3 : List Cut := [⟨4,5,false,(865169/1000000)⟩, ⟨4,13,true,(367991/500000)⟩, ⟨8,9,true,(530417/1000000)⟩, ⟨19,7,true,(81447/500000)⟩, ⟨9,7,false,(23671/50000)⟩, ⟨10,6,true,(163417/1000000)⟩, ⟨11,6,false,(428813/1000000)⟩, ⟨20,3,false,(865169/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((81447/500000),(558181/1000000)), ((7841/62500),(428813/1000000)), ((529671/1000000),(874607/1000000)), ((106341/250000),(864799/1000000)), ((23343/55000),(874607/1000000)), ((529671/1000000),(864799/1000000)), ((163417/1000000),(428813/1000000)), ((81447/500000),(23671/50000)), ((412063/1000000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((23343/125000),(31657/55000)), ((367991/500000),1)]
def cutGroup4 : List Cut := [⟨21,2,false,(874607/1000000)⟩, ⟨22,4,false,(874607/1000000)⟩, ⟨23,3,false,(864799/1000000)⟩, ⟨24,5,false,(864799/1000000)⟩, ⟨25,1,true,(7841/62500)⟩, ⟨15,1,false,(428813/1000000)⟩, ⟨26,0,true,(81447/500000)⟩, ⟨27,3,true,(106341/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((81447/500000),(545799/1000000)), ((8281/62500),(428813/1000000)), ((271413/500000),(874607/1000000)), ((106341/250000),(864799/1000000)), ((111097/250000),(874607/1000000)), ((536739/1000000),(864799/1000000)), ((163417/1000000),(428813/1000000)), ((81447/500000),(23671/50000)), ((2141/5000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((62659/500000),(31657/55000)), ((114533/500000),(31657/55000)), ((367991/500000),1)]
def cutGroup5 : List Cut := [⟨28,4,true,(111097/250000)⟩, ⟨16,2,true,(271413/500000)⟩, ⟨16,5,true,(536739/1000000)⟩, ⟨17,8,true,(2141/5000)⟩, ⟨29,1,true,(8281/62500)⟩, ⟨0,0,false,(545799/1000000)⟩, ⟨30,11,true,(62659/500000)⟩, ⟨18,12,true,(114533/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((81447/500000),(545799/1000000)), ((8281/62500),(428813/1000000)), ((271413/500000),(874237/1000000)), ((106341/250000),(864799/1000000)), ((111097/250000),(874607/1000000)), ((536739/1000000),(171187/200000)), ((4227/25000),(428813/1000000)), ((189373/1000000),(465571/1000000)), ((2141/5000),(220/251)), ((532119/1000000),(220/251)), ((358307/500000),1), ((62659/500000),(31657/55000)), ((114533/500000),(31657/55000)), ((764403/1000000),1)]
def cutGroup6 : List Cut := [⟨2,2,false,(874237/1000000)⟩, ⟨2,10,true,(358307/500000)⟩, ⟨4,5,false,(171187/200000)⟩, ⟨4,13,true,(764403/1000000)⟩, ⟨8,9,true,(532119/1000000)⟩, ⟨19,7,true,(189373/1000000)⟩, ⟨9,7,false,(465571/1000000)⟩, ⟨10,6,true,(4227/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((81447/500000),(545799/1000000)), ((8281/62500),(428813/1000000)), ((271413/500000),(8727/10000)), ((106341/250000),(213877/250000)), ((111097/250000),(8727/10000)), ((536739/1000000),(213877/250000)), ((4227/25000),(80829/200000)), ((189373/1000000),(465571/1000000)), ((2141/5000),(220/251)), ((532119/1000000),(220/251)), ((358307/500000),1), ((6269/50000),(31657/55000)), ((114533/500000),(31657/55000)), ((764403/1000000),1)]
def cutGroup7 : List Cut := [⟨11,6,false,(80829/200000)⟩, ⟨20,3,false,(171187/200000)⟩, ⟨31,4,false,(874237/1000000)⟩, ⟨32,11,true,(6269/50000)⟩, ⟨21,2,false,(8727/10000)⟩, ⟨22,4,false,(8727/10000)⟩, ⟨23,3,false,(213877/250000)⟩, ⟨24,5,false,(213877/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨25,1,true,(134273/1000000)⟩, ⟨15,1,false,(80829/200000)⟩, ⟨26,0,true,(189373/1000000)⟩, ⟨27,3,true,(6714/15625)⟩, ⟨28,4,true,(57363/125000)⟩, ⟨16,2,true,(138639/250000)⟩, ⟨16,5,true,(33977/62500)⟩, ⟨17,8,true,(219449/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck8
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hBPS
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact coordinate_bounds p hs hstate21


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (5,6,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-113805776751/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((424520763/6875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5829044476739/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-233946076151/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((495591296677/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-26469550677/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((36564085157/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-400179191/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1234686557/13750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-397846543929/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-33815436119/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (347374967/625000000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (302945813197/550000000000)⟩, ⟨125, false, (40249877547/50000000000)⟩, ⟨249, false, (12890544173/15625000000)⟩, ⟨124, false, (213877/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157932551479/250000000000)⟩, ⟨38, false, (62896951197/110000000000)⟩, ⟨34, false, (8160820443/10000000000)⟩, ⟨29, false, (1094973096639/2200000000000)⟩, ⟨28, false, (1227238269519/2200000000000)⟩, ⟨25, false, (131976370089/200000000000)⟩, ⟨24, false, (134193268761/200000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (63801164523/275000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (24747689577/110000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (277625033/625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (19422049987/62500000000)⟩, ⟨249, true, (625286401423/2200000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (6219816691/12500000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (1341242217429/5500000000000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (125587308513/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (347374967/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((347374967/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,9) false (302945813197/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((302945813197/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (40249877547/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((40249877547/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (12890544173/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((12890544173/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (213877/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((213877/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (157932551479/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((157932551479/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (62896951197/110000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((62896951197/110000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (8160820443/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((8160820443/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1094973096639/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1094973096639/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1227238269519/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1227238269519/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (131976370089/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((131976370089/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (134193268761/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((134193268761/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (63801164523/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-63801164523/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (24747689577/110000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-24747689577/110000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (277625033/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-277625033/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (19422049987/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-19422049987/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (625286401423/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-625286401423/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (6219816691/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-6219816691/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (1341242217429/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1341242217429/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (125587308513/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-125587308513/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,1,7,9⟩
def clause : Clause := [[(-1,[125, 579]), (-1,[257, 159]), (1,[259, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 6 0 2 5 9
def clause : Clause := [[(1,[25, 469]), (-1,[259, 46]), (-1,[59, 246]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [0, 19, 18], ⟨157, false, (1849/5000)⟩⟩, ⟨.polynomial 1, [54, 44, 52, 48, 9], ⟨56, true, (121369/1000000)⟩⟩, ⟨.polynomial 2, [57, 36, 56, 37, 15], ⟨289, true, (31371/200000)⟩⟩, ⟨.polynomial 3, [44, 32, 43, 37, 8], ⟨239, true, (6151/50000)⟩⟩, ⟨.polynomial 4, [40, 30, 38, 35, 6], ⟨246, true, (132001/1000000)⟩⟩, ⟨.polynomial 5, [55, 28, 54, 29, 14], ⟨389, true, (108709/1000000)⟩⟩, ⟨.polynomial 6, [46, 30, 44, 31, 7], ⟨234, true, (48737/500000)⟩⟩, ⟨.polynomial 7, [44, 25, 43, 26, 7], ⟨247, true, (129943/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (129943/1000000)⟩, ⟨234, true, (48737/500000)⟩, ⟨389, true, (108709/1000000)⟩, ⟨246, true, (132001/1000000)⟩, ⟨239, true, (6151/50000)⟩, ⟨289, true, (31371/200000)⟩, ⟨56, true, (121369/1000000)⟩, ⟨157, false, (1849/5000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 23, 40, 24, 7], ⟨259, true, (50769/500000)⟩⟩, ⟨.polynomial 9, [45, 25, 38, 30, 12], ⟨149, true, (77091/500000)⟩⟩, ⟨.polynomial 10, [40, 26, 39, 27, 13], ⟨189, true, (112641/1000000)⟩⟩, ⟨.polynomial 11, [62, 8, 54, 7, 61, 37, 21], ⟨368, true, (104427/1000000)⟩⟩, ⟨.polynomial 12, [3, 60, 58, 7, 66, 32, 24], ⟨469, true, (1207/8000)⟩⟩, ⟨.polynomial 13, [49, 28, 3, 45, 42, 32, 17], ⟨157, true, (104923/1000000)⟩⟩, ⟨.polynomial 14, [7, 28, 39, 40, 54, 1, 19], ⟨369, true, (108087/1000000)⟩⟩, ⟨.polynomial 15, [66, 58, 3], ⟨38, true, (290427/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (290427/1000000)⟩, ⟨369, true, (108087/1000000)⟩, ⟨157, true, (104923/1000000)⟩, ⟨469, true, (1207/8000)⟩, ⟨368, true, (104427/1000000)⟩, ⟨189, true, (112641/1000000)⟩, ⟨149, true, (77091/500000)⟩, ⟨259, true, (50769/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 58, 1], ⟨39, true, (294087/1000000)⟩⟩, ⟨.polynomial 17, [9, 49, 36], ⟨245, true, (315943/1000000)⟩⟩, ⟨.polynomial 18, [37, 36, 4], ⟨145, true, (290923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [30, 46, 62, 75, 63, 48, 8], ⟨169, true, (127283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [30, 46, 62, 76, 4, 58, 14], ⟨368, true, (5313/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [28, 43, 52, 60, 55, 44, 11], ⟨469, true, (45937/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,2, true⟩, [28, 41, 54, 14, 35, 34], ⟨27, false, (115689/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [29, 42, 55, 15, 52, 13, 39], ⟨179, true, (25263/200000)⟩⟩]
def state2 : List Endpoint := [⟨179, true, (25263/200000)⟩, ⟨27, false, (115689/200000)⟩, ⟨469, true, (45937/250000)⟩, ⟨368, true, (5313/40000)⟩, ⟨169, true, (127283/1000000)⟩, ⟨145, true, (290923/1000000)⟩, ⟨245, true, (315943/1000000)⟩, ⟨39, true, (294087/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨179, true, (25263/200000)⟩, ⟨27, false, (115689/200000)⟩, ⟨469, true, (45937/250000)⟩, ⟨368, true, (5313/40000)⟩, ⟨169, true, (127283/1000000)⟩, ⟨145, true, (290923/1000000)⟩, ⟨245, true, (315943/1000000)⟩, ⟨39, true, (294087/1000000)⟩, ⟨157, true, (104923/1000000)⟩, ⟨234, true, (48737/500000)⟩, ⟨56, true, (121369/1000000)⟩, ⟨145, false, (347374967/625000000)⟩, ⟨129, false, (302945813197/550000000000)⟩, ⟨125, false, (40249877547/50000000000)⟩, ⟨249, false, (12890544173/15625000000)⟩, ⟨124, false, (213877/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157932551479/250000000000)⟩, ⟨38, false, (62896951197/110000000000)⟩, ⟨34, false, (8160820443/10000000000)⟩, ⟨29, false, (1094973096639/2200000000000)⟩, ⟨25, false, (131976370089/200000000000)⟩, ⟨24, false, (134193268761/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (24747689577/110000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (277625033/625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (6219816691/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (125587308513/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 6, 7, 10, 17, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 42, 43, 46, 47, 48, 49, 50, 52, 55, 56, 60, 62, 63, 64, 66, 67, 68, 69, 72, 75, 76, 77, 80, 81] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [11, 8, 25, 26, 43, 10, 42], ⟨67, true, (48873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [12, 9, 26, 27, 7, 36], ⟨247, true, (34031/250000)⟩⟩, ⟨.polynomial 19, [48, 20], ⟨58, true, (279769/1000000)⟩⟩, ⟨.polynomial 20, [38, 15], ⟨249, true, (57041/200000)⟩⟩, ⟨.polynomial 21, [48, 44, 7], ⟨38, true, (12753/40000)⟩⟩, ⟨.polynomial 22, [3, 39, 31], ⟨245, true, (80531/250000)⟩⟩, ⟨.polynomial 23, [39, 37, 10], ⟨129, true, (313283/1000000)⟩⟩, ⟨.polynomial 1, [53, 47, 51, 4, 25], ⟨56, true, (127209/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (127209/1000000)⟩, ⟨129, true, (313283/1000000)⟩, ⟨245, true, (80531/250000)⟩, ⟨38, true, (12753/40000)⟩, ⟨249, true, (57041/200000)⟩, ⟨58, true, (279769/1000000)⟩, ⟨247, true, (34031/250000)⟩, ⟨67, true, (48873/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 5, [3, 36, 15, 37, 27], ⟨389, true, (1897/15625)⟩⟩, ⟨.polynomial 7, [3, 34, 44, 35, 20], ⟨247, true, (137159/1000000)⟩⟩, ⟨.polynomial 9, [45, 34, 3, 15, 23], ⟨149, true, (10669/62500)⟩⟩, ⟨.polynomial 13, [46, 34, 0, 45, 4, 37, 25], ⟨157, true, (2213/20000)⟩⟩, ⟨.polynomial 14, [21, 16, 42, 43, 50, 14, 27], ⟨369, true, (61357/500000)⟩⟩, ⟨.polynomial 16, [57, 52, 0], ⟨39, true, (154357/500000)⟩⟩, ⟨.polynomial 17, [4, 48, 40], ⟨245, true, (323159/1000000)⟩⟩, ⟨.polynomial 18, [41, 40, 3], ⟨145, true, (5933/20000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (5933/20000)⟩, ⟨245, true, (323159/1000000)⟩, ⟨39, true, (154357/500000)⟩, ⟨369, true, (61357/500000)⟩, ⟨157, true, (2213/20000)⟩, ⟨149, true, (10669/62500)⟩, ⟨247, true, (137159/1000000)⟩, ⟨389, true, (1897/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [17, 48, 15, 63, 57, 9, 16], ⟨169, true, (135579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [37, 48, 56, 64, 12, 53, 8], ⟨368, true, (17563/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [35, 45, 51, 55, 14, 46, 7], ⟨469, true, (3911/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,2, true⟩, [35, 45, 53, 9, 41, 40], ⟨27, false, (578329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [36, 46, 54, 10, 13, 9, 44], ⟨179, true, (133163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 9, 46, 47, 64, 13, 63], ⟨67, true, (24681/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [33, 10, 47, 48, 7, 57], ⟨247, true, (34333/250000)⟩⟩, ⟨.polynomial 21, [67, 63, 5], ⟨38, true, (40813/125000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (40813/125000)⟩, ⟨247, true, (34333/250000)⟩, ⟨67, true, (24681/250000)⟩, ⟨179, true, (133163/1000000)⟩, ⟨27, false, (578329/1000000)⟩, ⟨469, true, (3911/20000)⟩, ⟨368, true, (17563/125000)⟩, ⟨169, true, (135579/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 22, [1, 58, 50], ⟨245, true, (80833/250000)⟩⟩, ⟨.polynomial 23, [58, 56, 8], ⟨129, true, (321579/1000000)⟩⟩, ⟨.polynomial 5, [2, 54, 12, 55, 45], ⟨389, true, (15649/125000)⟩⟩, ⟨.polynomial 7, [2, 52, 62, 53, 38], ⟨247, true, (137361/1000000)⟩⟩, ⟨.polynomial 9, [63, 52, 2, 12, 41], ⟨149, true, (17599/100000)⟩⟩, ⟨.polynomial 13, [64, 52, 0, 63, 3, 55, 43], ⟨157, true, (112181/1000000)⟩⟩, ⟨.polynomial 14, [39, 13, 60, 61, 68, 11, 45], ⟨369, true, (31877/250000)⟩⟩, ⟨.polynomial 16, [75, 70, 0], ⟨39, true, (78377/250000)⟩⟩]
def state6 : List Endpoint := [⟨39, true, (78377/250000)⟩, ⟨369, true, (31877/250000)⟩, ⟨157, true, (112181/1000000)⟩, ⟨149, true, (17599/100000)⟩, ⟨247, true, (137361/1000000)⟩, ⟨389, true, (15649/125000)⟩, ⟨129, true, (321579/1000000)⟩, ⟨245, true, (80833/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨39, true, (78377/250000)⟩, ⟨157, true, (112181/1000000)⟩, ⟨149, true, (17599/100000)⟩, ⟨247, true, (137361/1000000)⟩, ⟨389, true, (15649/125000)⟩, ⟨129, true, (321579/1000000)⟩, ⟨38, true, (40813/125000)⟩, ⟨67, true, (24681/250000)⟩, ⟨179, true, (133163/1000000)⟩, ⟨27, false, (578329/1000000)⟩, ⟨249, true, (57041/200000)⟩, ⟨234, true, (48737/500000)⟩, ⟨145, false, (347374967/625000000)⟩, ⟨125, false, (40249877547/50000000000)⟩, ⟨249, false, (12890544173/15625000000)⟩, ⟨124, false, (213877/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157932551479/250000000000)⟩, ⟨34, false, (8160820443/10000000000)⟩, ⟨29, false, (1094973096639/2200000000000)⟩, ⟨25, false, (131976370089/200000000000)⟩, ⟨24, false, (134193268761/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (24747689577/110000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (277625033/625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (6219816691/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 28, 41, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 80] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 17, [3, 33, 25], ⟨245, true, (323361/1000000)⟩⟩, ⟨.polynomial 18, [26, 25, 2], ⟨145, true, (298181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [11, 33, 9, 45, 42, 7, 10], ⟨169, true, (69239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [22, 33, 41, 46, 9, 38, 7], ⟨368, true, (71323/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [21, 30, 36, 40, 14, 31, 6], ⟨469, true, (199279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,2, true⟩, [21, 30, 38, 8, 26, 25], ⟨27, false, (289163/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [22, 31, 39, 9, 11, 8, 29], ⟨179, true, (67497/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [19, 8, 31, 32, 6, 41], ⟨247, true, (27473/200000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (27473/200000)⟩, ⟨179, true, (67497/500000)⟩, ⟨27, false, (289163/500000)⟩, ⟨469, true, (199279/1000000)⟩, ⟨368, true, (71323/500000)⟩, ⟨169, true, (69239/500000)⟩, ⟨145, true, (298181/1000000)⟩, ⟨245, true, (323361/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [49, 47, 4], ⟨38, true, (164323/500000)⟩⟩, ⟨.polynomial 22, [1, 42, 34], ⟨245, true, (64673/200000)⟩⟩, ⟨.polynomial 23, [42, 40, 7], ⟨129, true, (162239/500000)⟩⟩, ⟨.polynomial 5, [2, 38, 11, 39, 29], ⟨389, true, (15791/125000)⟩⟩, ⟨.polynomial 7, [2, 36, 46, 37, 24], ⟨247, true, (68683/500000)⟩⟩, ⟨.polynomial 9, [47, 36, 2, 11, 26], ⟨149, true, (7107/40000)⟩⟩, ⟨.polynomial 13, [48, 36, 0, 47, 3, 39, 28], ⟨157, true, (56349/500000)⟩⟩, ⟨.polynomial 14, [26, 12, 44, 45, 52, 10, 30], ⟨369, true, (64527/500000)⟩⟩]
def state8 : List Endpoint := [⟨369, true, (64527/500000)⟩, ⟨157, true, (56349/500000)⟩, ⟨149, true, (7107/40000)⟩, ⟨247, true, (68683/500000)⟩, ⟨389, true, (15791/125000)⟩, ⟨129, true, (162239/500000)⟩, ⟨245, true, (64673/200000)⟩, ⟨38, true, (164323/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [57, 54, 0], ⟨39, true, (157527/500000)⟩⟩, ⟨.polynomial 18, [42, 41, 2], ⟨145, true, (149349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [12, 49, 25, 61, 58, 7, 11], ⟨169, true, (139267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [38, 49, 57, 62, 10, 54, 7], ⟨368, true, (71629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [37, 46, 52, 56, 30, 47, 6], ⟨469, true, (50117/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [37, 46, 54, 8, 10, 7, 44], ⟨179, true, (135611/1000000)⟩⟩, ⟨.polynomial 21, [63, 61, 2], ⟨38, true, (164629/500000)⟩⟩, ⟨.polynomial 23, [55, 53, 4], ⟨129, true, (325267/1000000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (325267/1000000)⟩, ⟨38, true, (164629/500000)⟩, ⟨179, true, (135611/1000000)⟩, ⟨469, true, (50117/250000)⟩, ⟨368, true, (71629/500000)⟩, ⟨169, true, (139267/1000000)⟩, ⟨145, true, (149349/500000)⟩, ⟨39, true, (157527/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [1, 51, 7, 52, 42], ⟨389, true, (126673/1000000)⟩⟩, ⟨.polynomial 9, [59, 48, 1, 7, 38], ⟨149, true, (2784/15625)⟩⟩, ⟨.polynomial 13, [60, 48, 0, 59, 2, 51, 40], ⟨157, true, (112843/1000000)⟩⟩, ⟨.polynomial 14, [38, 8, 56, 57, 64, 6, 42], ⟨369, true, (32383/250000)⟩⟩, ⟨.polynomial 16, [69, 66, 0], ⟨39, true, (78883/250000)⟩⟩, ⟨.polynomial 18, [54, 53, 2], ⟨145, true, (298843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [24, 61, 37, 73, 70, 6, 8], ⟨169, true, (139501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [50, 61, 69, 74, 8, 66, 6], ⟨368, true, (143437/1000000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (143437/1000000)⟩, ⟨169, true, (139501/1000000)⟩, ⟨145, true, (298843/1000000)⟩, ⟨39, true, (78883/250000)⟩, ⟨369, true, (32383/250000)⟩, ⟨157, true, (112843/1000000)⟩, ⟨149, true, (2784/15625)⟩, ⟨389, true, (126673/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨368, true, (143437/1000000)⟩, ⟨169, true, (139501/1000000)⟩, ⟨145, true, (298843/1000000)⟩, ⟨39, true, (78883/250000)⟩, ⟨149, true, (2784/15625)⟩, ⟨129, true, (325267/1000000)⟩, ⟨247, true, (68683/500000)⟩, ⟨27, false, (289163/500000)⟩, ⟨67, true, (24681/250000)⟩, ⟨249, true, (57041/200000)⟩, ⟨234, true, (48737/500000)⟩, ⟨125, false, (40249877547/50000000000)⟩, ⟨249, false, (12890544173/15625000000)⟩, ⟨124, false, (213877/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (157932551479/250000000000)⟩, ⟨34, false, (8160820443/10000000000)⟩, ⟨29, false, (1094973096639/2200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (24747689577/110000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (277625033/625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (6219816691/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 6, 8, 19, 26, 39, 42, 43, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [15, 22, 28, 32, 9, 23, 4], ⟨469, true, (100411/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [15, 22, 30, 7, 6, 5, 20], ⟨179, true, (27157/200000)⟩⟩, ⟨.polynomial 21, [39, 37, 2], ⟨38, true, (329437/1000000)⟩⟩, ⟨.polynomial 23, [31, 29, 4], ⟨129, true, (325501/1000000)⟩⟩, ⟨.polynomial 5, [1, 27, 7, 28, 20], ⟨389, true, (126777/1000000)⟩⟩, ⟨.polynomial 9, [35, 24, 1, 7, 16], ⟨149, true, (89161/500000)⟩⟩, ⟨.polynomial 13, [36, 24, 0, 35, 2, 27, 18], ⟨157, true, (56443/500000)⟩⟩, ⟨.polynomial 14, [17, 8, 32, 33, 40, 6, 20], ⟨369, true, (64837/500000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (64837/500000)⟩, ⟨157, true, (56443/500000)⟩, ⟨149, true, (89161/500000)⟩, ⟨389, true, (126777/1000000)⟩, ⟨129, true, (325501/1000000)⟩, ⟨38, true, (329437/1000000)⟩, ⟨179, true, (27157/200000)⟩, ⟨469, true, (100411/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [45, 42, 0], ⟨39, true, (157837/500000)⟩⟩, ⟨.polynomial 18, [30, 29, 2], ⟨145, true, (149443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [17, 37, 18, 49, 46, 6, 8], ⟨169, true, (139569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [28, 37, 45, 50, 8, 42, 6], ⟨368, true, (14349/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [27, 34, 40, 44, 21, 35, 6], ⟨469, true, (8037/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [27, 34, 42, 19, 9, 7, 32], ⟨179, true, (135837/1000000)⟩⟩, ⟨.polynomial 21, [51, 49, 2], ⟨38, true, (32949/100000)⟩⟩, ⟨.polynomial 23, [43, 41, 4], ⟨129, true, (325569/1000000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (325569/1000000)⟩, ⟨38, true, (32949/100000)⟩, ⟨179, true, (135837/1000000)⟩, ⟨469, true, (8037/40000)⟩, ⟨368, true, (14349/100000)⟩, ⟨169, true, (139569/1000000)⟩, ⟨145, true, (149443/500000)⟩, ⟨39, true, (157837/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 5, [1, 39, 7, 40, 32], ⟨389, true, (15851/125000)⟩⟩, ⟨.polynomial 9, [47, 36, 1, 7, 28], ⟨149, true, (35673/200000)⟩⟩, ⟨.polynomial 13, [48, 36, 0, 47, 2, 39, 30], ⟨157, true, (112899/1000000)⟩⟩, ⟨.polynomial 14, [29, 8, 44, 45, 52, 6, 32], ⟨369, true, (25943/200000)⟩⟩, ⟨.polynomial 16, [57, 54, 0], ⟨39, true, (63143/200000)⟩⟩, ⟨.polynomial 18, [42, 41, 2], ⟨145, true, (298899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [29, 49, 30, 61, 58, 6, 8], ⟨169, true, (139589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [40, 49, 57, 62, 8, 54, 6], ⟨368, true, (71753/500000)⟩⟩]
def state13 : List Endpoint := [⟨368, true, (71753/500000)⟩, ⟨169, true, (139589/1000000)⟩, ⟨145, true, (298899/1000000)⟩, ⟨39, true, (63143/200000)⟩, ⟨369, true, (25943/200000)⟩, ⟨157, true, (112899/1000000)⟩, ⟨149, true, (35673/200000)⟩, ⟨389, true, (15851/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [39, 46, 52, 56, 33, 47, 6], ⟨469, true, (40191/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [39, 46, 54, 31, 9, 7, 44], ⟨179, true, (135851/1000000)⟩⟩, ⟨.polynomial 21, [63, 61, 2], ⟨38, true, (164753/500000)⟩⟩, ⟨.polynomial 23, [55, 53, 4], ⟨129, true, (325589/1000000)⟩⟩, ⟨.polynomial 5, [1, 51, 7, 52, 44], ⟨389, true, (126817/1000000)⟩⟩, ⟨.polynomial 9, [59, 48, 1, 7, 40], ⟨149, true, (178377/1000000)⟩⟩, ⟨.polynomial 13, [60, 48, 0, 59, 2, 51, 42], ⟨157, true, (56451/500000)⟩⟩, ⟨.polynomial 14, [41, 8, 56, 57, 64, 6, 44], ⟨369, true, (2027/15625)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (2027/15625)⟩, ⟨157, true, (56451/500000)⟩, ⟨149, true, (178377/1000000)⟩, ⟨389, true, (126817/1000000)⟩, ⟨129, true, (325589/1000000)⟩, ⟨38, true, (164753/500000)⟩, ⟨179, true, (135851/1000000)⟩, ⟨469, true, (40191/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨369, true, (2027/15625)⟩, ⟨157, true, (56451/500000)⟩, ⟨149, true, (178377/1000000)⟩, ⟨389, true, (126817/1000000)⟩, ⟨129, true, (325589/1000000)⟩, ⟨38, true, (164753/500000)⟩, ⟨179, true, (135851/1000000)⟩, ⟨247, true, (68683/500000)⟩, ⟨27, false, (289163/500000)⟩, ⟨67, true, (24681/250000)⟩, ⟨125, false, (40249877547/50000000000)⟩, ⟨249, false, (12890544173/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨34, false, (8160820443/10000000000)⟩, ⟨29, false, (1094973096639/2200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨349, true, (24747689577/110000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (6219816691/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 43, 44, 46, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [30, 27, 0], ⟨39, true, (19733/62500)⟩⟩, ⟨.polynomial 18, [19, 18, 2], ⟨145, true, (149451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [10, 24, 11, 34, 31, 6, 8], ⟨169, true, (27919/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [17, 24, 30, 35, 8, 29, 6], ⟨368, true, (14351/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [16, 22, 28, 11, 8, 6, 20], ⟨179, true, (8491/62500)⟩⟩, ⟨.polynomial 21, [35, 33, 1], ⟨38, true, (32951/100000)⟩⟩, ⟨.polynomial 23, [29, 27, 3], ⟨129, true, (65119/200000)⟩⟩, ⟨.polynomial 5, [1, 26, 6, 27, 20], ⟨389, true, (6341/50000)⟩⟩]
def state15 : List Endpoint := [⟨389, true, (6341/50000)⟩, ⟨129, true, (65119/200000)⟩, ⟨38, true, (32951/100000)⟩, ⟨179, true, (8491/62500)⟩, ⟨368, true, (14351/100000)⟩, ⟨169, true, (27919/200000)⟩, ⟨145, true, (149451/500000)⟩, ⟨39, true, (19733/62500)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [33, 24, 1, 6, 18], ⟨149, true, (178381/1000000)⟩⟩, ⟨.polynomial 13, [34, 24, 0, 33, 2, 27, 20], ⟨157, true, (112903/1000000)⟩⟩, ⟨.polynomial 18, [28, 27, 0], ⟨145, true, (298903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [19, 33, 20, 43, 40, 4, 6], ⟨169, true, (139597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [26, 33, 39, 44, 6, 38, 4], ⟨368, true, (17939/125000)⟩⟩, ⟨.polynomial 21, [43, 41, 0], ⟨38, true, (41189/125000)⟩⟩, ⟨.polynomial 23, [37, 35, 2], ⟨129, true, (325597/1000000)⟩⟩, ⟨.polynomial 9, [40, 31, 0, 4, 25], ⟨149, true, (89191/500000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (89191/500000)⟩, ⟨129, true, (325597/1000000)⟩, ⟨38, true, (41189/125000)⟩, ⟨368, true, (17939/125000)⟩, ⟨169, true, (139597/1000000)⟩, ⟨145, true, (298903/1000000)⟩, ⟨157, true, (112903/1000000)⟩, ⟨149, true, (178381/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨149, true, (89191/500000)⟩, ⟨129, true, (325597/1000000)⟩, ⟨38, true, (41189/125000)⟩, ⟨249, false, (12890544173/15625000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (6219816691/12500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 27, 31, 32, 33, 34, 36, 37, 39, 40, 41, 44, 46, 47, 49] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [12, 4, 0, 11, 1, 7, 3], ⟨157, true, (14113/125000)⟩⟩, ⟨.polynomial 18, [8, 7, 0], ⟨145, true, (37363/125000)⟩⟩, ⟨.polynomial 24, [0], ⟨134, false, (87637/125000)⟩⟩]
def state17 : List Endpoint := [⟨134, false, (87637/125000)⟩, ⟨145, true, (37363/125000)⟩, ⟨157, true, (14113/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-41189/125000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-325597/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((87637/125000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6]), (-1,[1])]
def factor18 : Polynomial := [(-1,[7]), (1,[0])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (41189/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((41189/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (325597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((325597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (87637/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((87637/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((232101/1000000),(25679/50000)), ((151557/1000000),(187033/500000)), ((289679/500000),(424619/500000)), ((8769/20000),(401749/500000)), ((496161/1000000),(424619/500000)), ((57013/100000),(13058/15625)), ((45437/250000),(187033/500000)), ((232101/1000000),(444163/1000000)), ((452829/1000000),(220/251)), ((34059/62500),(220/251)), ((785877/1000000),1), ((186633/1000000),(31657/55000)), ((141581/500000),(31657/55000)), ((163349/200000),1)]

def box0 : Box := [((189373/1000000),(535811/1000000)), ((139611/1000000),(80829/200000)), ((138639/250000),(216773/250000)), ((6714/15625),(827579/1000000)), ((463439/1000000),(8727/10000)), ((33977/62500),(213877/250000)), ((4227/25000),(80829/200000)), ((189373/1000000),(465571/1000000)), ((219449/500000),(220/251)), ((532119/1000000),(220/251)), ((372187/500000),1), ((7789/50000),(31657/55000)), ((259657/1000000),(31657/55000)), ((764403/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(139611/1000000)⟩, ⟨1,11,true,(7789/50000)⟩, ⟨2,0,false,(535811/1000000)⟩, ⟨3,12,true,(259657/1000000)⟩, ⟨4,2,false,(216773/250000)⟩, ⟨4,10,true,(372187/500000)⟩, ⟨5,3,false,(827579/1000000)⟩, ⟨6,4,true,(463439/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((189373/1000000),(535811/1000000)), ((139611/1000000),(80829/200000)), ((138639/250000),(216773/250000)), ((6714/15625),(827579/1000000)), ((463439/1000000),(216773/250000)), ((33977/62500),(424149/500000)), ((4343/25000),(77963/200000)), ((104181/500000),(91777/200000)), ((219449/500000),(220/251)), ((536767/1000000),(220/251)), ((372187/500000),1), ((7789/50000),(31657/55000)), ((259657/1000000),(31657/55000)), ((392991/500000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(424149/500000)⟩, ⟨6,13,true,(392991/500000)⟩, ⟨7,9,true,(536767/1000000)⟩, ⟨8,7,true,(104181/500000)⟩, ⟨9,7,false,(91777/200000)⟩, ⟨10,6,true,(4343/25000)⟩, ⟨11,6,false,(77963/200000)⟩, ⟨12,4,false,(216773/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((104181/500000),(535811/1000000)), ((70871/500000),(77963/200000)), ((138639/250000),(430783/500000)), ((108359/250000),(827579/1000000)), ((469911/1000000),(430783/500000)), ((33977/62500),(211373/250000)), ((4343/25000),(77963/200000)), ((104181/500000),(91777/200000)), ((219449/500000),(220/251)), ((536767/1000000),(220/251)), ((372187/500000),1), ((7789/50000),(31657/55000)), ((259657/1000000),(31657/55000)), ((392991/500000),1)]
def cutGroup2 : List Cut := [⟨13,2,false,(430783/500000)⟩, ⟨14,4,false,(430783/500000)⟩, ⟨15,5,false,(211373/250000)⟩, ⟨16,1,true,(70871/500000)⟩, ⟨17,1,false,(77963/200000)⟩, ⟨18,0,true,(104181/500000)⟩, ⟨19,3,true,(108359/250000)⟩, ⟨20,4,true,(469911/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((104181/500000),(8151/15625)), ((145967/1000000),(77963/200000)), ((282991/500000),(85829/100000)), ((108359/250000),(827579/1000000)), ((469911/1000000),(430783/500000)), ((555423/1000000),(211373/250000)), ((4343/25000),(77963/200000)), ((104181/500000),(91777/200000)), ((112269/250000),(220/251)), ((536767/1000000),(220/251)), ((372187/500000),1), ((171313/1000000),(31657/55000)), ((54839/200000),(31657/55000)), ((392991/500000),1)]
def cutGroup3 : List Cut := [⟨21,2,true,(282991/500000)⟩, ⟨21,5,true,(555423/1000000)⟩, ⟨22,8,true,(112269/250000)⟩, ⟨0,1,true,(145967/1000000)⟩, ⟨1,11,true,(171313/1000000)⟩, ⟨2,0,false,(8151/15625)⟩, ⟨3,12,true,(54839/200000)⟩, ⟨4,2,false,(85829/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((104181/500000),(8151/15625)), ((145967/1000000),(77963/200000)), ((282991/500000),(85829/100000)), ((108359/250000),(203201/250000)), ((241691/500000),(430783/500000)), ((555423/1000000),(210417/250000)), ((4343/25000),(77963/200000)), ((222083/1000000),(224841/500000)), ((112269/250000),(220/251)), ((270751/500000),(220/251)), ((768201/1000000),1), ((171313/1000000),(31657/55000)), ((54839/200000),(31657/55000)), ((804853/1000000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(768201/1000000)⟩, ⟨5,3,false,(203201/250000)⟩, ⟨6,4,true,(241691/500000)⟩, ⟨6,5,false,(210417/250000)⟩, ⟨6,13,true,(804853/1000000)⟩, ⟨7,9,true,(270751/500000)⟩, ⟨8,7,true,(222083/1000000)⟩, ⟨9,7,false,(224841/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((104181/500000),(8151/15625)), ((147263/1000000),(380351/1000000)), ((282991/500000),(427513/500000)), ((108359/250000),(203201/250000)), ((241691/500000),(427513/500000)), ((555423/1000000),(167977/200000)), ((7139/40000),(380351/1000000)), ((222083/1000000),(224841/500000)), ((112269/250000),(220/251)), ((270751/500000),(220/251)), ((768201/1000000),1), ((171313/1000000),(31657/55000)), ((54839/200000),(31657/55000)), ((804853/1000000),1)]
def cutGroup5 : List Cut := [⟨10,6,true,(7139/40000)⟩, ⟨11,6,false,(380351/1000000)⟩, ⟨12,4,false,(85829/100000)⟩, ⟨13,2,false,(427513/500000)⟩, ⟨14,4,false,(427513/500000)⟩, ⟨15,5,false,(167977/200000)⟩, ⟨16,1,true,(147263/1000000)⟩, ⟨17,1,false,(380351/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((222083/1000000),(25679/50000)), ((150533/1000000),(380351/1000000)), ((17923/31250),(427513/500000)), ((218121/500000),(203201/250000)), ((241691/500000),(427513/500000)), ((28169/50000),(167977/200000)), ((7139/40000),(380351/1000000)), ((222083/1000000),(224841/500000)), ((451043/1000000),(220/251)), ((270751/500000),(220/251)), ((768201/1000000),1), ((186633/1000000),(31657/55000)), ((54839/200000),(31657/55000)), ((804853/1000000),1)]
def cutGroup6 : List Cut := [⟨18,0,true,(222083/1000000)⟩, ⟨19,3,true,(218121/500000)⟩, ⟨21,2,true,(17923/31250)⟩, ⟨21,5,true,(28169/50000)⟩, ⟨22,8,true,(451043/1000000)⟩, ⟨0,1,true,(150533/1000000)⟩, ⟨1,11,true,(186633/1000000)⟩, ⟨2,0,false,(25679/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((222083/1000000),(25679/50000)), ((150533/1000000),(380351/1000000)), ((17923/31250),(851479/1000000)), ((218121/500000),(401749/500000)), ((496161/1000000),(427513/500000)), ((28169/50000),(418687/500000)), ((7139/40000),(380351/1000000)), ((222083/1000000),(224841/500000)), ((451043/1000000),(220/251)), ((34059/62500),(220/251)), ((785877/1000000),1), ((186633/1000000),(31657/55000)), ((141581/500000),(31657/55000)), ((163349/200000),1)]
def cutGroup7 : List Cut := [⟨3,12,true,(141581/500000)⟩, ⟨4,2,false,(851479/1000000)⟩, ⟨4,10,true,(785877/1000000)⟩, ⟨5,3,false,(401749/500000)⟩, ⟨6,4,true,(496161/1000000)⟩, ⟨6,5,false,(418687/500000)⟩, ⟨6,13,true,(163349/200000)⟩, ⟨7,9,true,(34059/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((222083/1000000),(25679/50000)), ((150533/1000000),(380351/1000000)), ((17923/31250),(424619/500000)), ((218121/500000),(401749/500000)), ((496161/1000000),(424619/500000)), ((28169/50000),(13058/15625)), ((45437/250000),(187033/500000)), ((232101/1000000),(444163/1000000)), ((451043/1000000),(220/251)), ((34059/62500),(220/251)), ((785877/1000000),1), ((186633/1000000),(31657/55000)), ((141581/500000),(31657/55000)), ((163349/200000),1)]
def cutGroup8 : List Cut := [⟨8,7,true,(232101/1000000)⟩, ⟨9,7,false,(444163/1000000)⟩, ⟨10,6,true,(45437/250000)⟩, ⟨11,6,false,(187033/500000)⟩, ⟨12,4,false,(851479/1000000)⟩, ⟨13,2,false,(424619/500000)⟩, ⟨14,4,false,(424619/500000)⟩, ⟨15,5,false,(13058/15625)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨16,1,true,(151557/1000000)⟩, ⟨17,1,false,(187033/500000)⟩, ⟨18,0,true,(232101/1000000)⟩, ⟨19,3,true,(8769/20000)⟩, ⟨21,2,true,(289679/500000)⟩, ⟨21,5,true,(57013/100000)⟩, ⟨22,8,true,(452829/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  exact coordinate_bounds p hbox hs hstate17


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmppmm
