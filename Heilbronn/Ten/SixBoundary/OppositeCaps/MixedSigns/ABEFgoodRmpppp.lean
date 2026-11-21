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

/-! The scalar contradiction of the AB/EF route rmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [[(1,[12, 268]), (-1,[26, 128]), (-1,[28, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [[(-1,[36, 128]), (1,[368, 12]), (-1,[68, 123]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (1,[124, 57]), (-1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,1,0,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.1
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 8 4 5 0 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (5,1,0,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 45, 37], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [48, 26, 46, 29, 13], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 2, [48, 29, 46, 30, 16], ⟨128, true, (3269/15625)⟩⟩, ⟨.polynomial 3, [48, 0, 47, 28, 15], ⟨268, true, (104761/1000000)⟩⟩, ⟨.polynomial 4, [37, 29, 35, 32, 3], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [46, 28, 44, 29, 16], ⟨138, true, (85997/500000)⟩⟩, ⟨.polynomial 6, [35, 24, 34, 26, 7], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 7, [31, 26, 30, 28, 10], ⟨148, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (22731/200000)⟩, ⟨247, true, (22731/200000)⟩, ⟨138, true, (85997/500000)⟩, ⟨123, true, (3819/40000)⟩, ⟨268, true, (104761/1000000)⟩, ⟨128, true, (3269/15625)⟩, ⟨246, true, (75469/500000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 23, 43, 30, 10], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 9, [52, 34, 46, 4, 49, 37, 21], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 10, [50, 7, 44, 5, 49, 35, 22], ⟨368, true, (125247/1000000)⟩⟩, ⟨.polynomial 11, [53, 36, 33, 56, 2, 42, 20], ⟨256, true, (13297/100000)⟩⟩, ⟨.polynomial 12, [57, 49, 10], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 13, [58, 47, 9], ⟨28, true, (290761/1000000)⟩⟩, ⟨.polynomial 14, [54, 51, 4], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 15, [55, 49, 4], ⟨38, true, (311247/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (311247/1000000)⟩, ⟨34, true, (14297/40000)⟩, ⟨28, true, (290761/1000000)⟩, ⟨24, true, (168469/500000)⟩, ⟨256, true, (13297/100000)⟩, ⟨368, true, (125247/1000000)⟩, ⟨346, true, (6857/40000)⟩, ⟨15, true, (11851/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 42, 36], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 17, [59, 25], ⟨58, true, (185623/1000000)⟩⟩, ⟨.polynomial 18, [1, 18], ⟨258, true, (77859/500000)⟩⟩, ⟨.polynomial 19, [65], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 20, [41], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 21, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 22, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [35, 48, 59, 68, 10, 51], ⟨246, true, (163371/1000000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨258, true, (77859/500000)⟩, ⟨58, true, (185623/1000000)⟩, ⟨245, true, (59931/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [36, 49, 60, 69, 10, 21], ⟨268, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [37, 50, 61, 70, 10, 58, 49], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [38, 51, 62, 71, 68, 58, 48], ⟨356, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [39, 52, 63, 72, 11, 57, 21], ⟨368, true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 2, 65, 68, 8, 50, 49], ⟨156, true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [37, 1, 63, 69, 71, 11], ⟨56, true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [38, 2, 64, 70, 44, 63, 57], ⟨246, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [39, 3, 65, 71, 44, 63, 12], ⟨256, false, (426839/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, false, (426839/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨56, true, (98567/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨368, true, (156781/1000000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨268, true, (26821/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [33, 48, 50, 52, 15, 60], ⟨247, true, (1828/15625)⟩⟩, ⟨.polynomial 23, [71, 11], ⟨58, true, (241439/1000000)⟩⟩, ⟨.polynomial 24, [18, 44], ⟨358, true, (1997/20000)⟩⟩, ⟨.polynomial 0, [80, 72, 11], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 25, [81, 6, 24], ⟨25, true, (324537/1000000)⟩⟩, ⟨.polynomial 26, [82, 71, 12], ⟨28, true, (73321/250000)⟩⟩, ⟨.polynomial 27, [78, 75, 12], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 28, [79, 9, 12], ⟨35, true, (426797/1000000)⟩⟩]
def state4 : List Endpoint := [⟨35, true, (426797/1000000)⟩, ⟨34, true, (81371/200000)⟩, ⟨28, true, (73321/250000)⟩, ⟨25, true, (324537/1000000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨358, true, (1997/20000)⟩, ⟨58, true, (241439/1000000)⟩, ⟨247, true, (1828/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 29, [80, 74, 12], ⟨38, true, (342781/1000000)⟩⟩, ⟨.polynomial 30, [8, 67, 61], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 31, [6, 22, 88, 80, 55], ⟨14, true, (794/3125)⟩⟩, ⟨.polynomial 32, [3, 77, 83, 9, 51], ⟨56, true, (10797/100000)⟩⟩, ⟨.polynomial 1, [8, 69, 89, 72, 56], ⟨246, true, (166039/1000000)⟩⟩, ⟨.polynomial 2, [91, 72, 7, 73, 59], ⟨128, true, (109001/500000)⟩⟩, ⟨.polynomial 3, [91, 0, 8, 71, 58], ⟨268, true, (109711/1000000)⟩⟩, ⟨.polynomial 5, [88, 70, 6, 71, 58], ⟨138, true, (40849/200000)⟩⟩]
def state5 : List Endpoint := [⟨138, true, (40849/200000)⟩, ⟨268, true, (109711/1000000)⟩, ⟨128, true, (109001/500000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨56, true, (10797/100000)⟩, ⟨14, true, (794/3125)⟩, ⟨245, true, (18937/62500)⟩, ⟨38, true, (342781/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨138, true, (40849/200000)⟩, ⟨268, true, (109711/1000000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨56, true, (10797/100000)⟩, ⟨14, true, (794/3125)⟩, ⟨245, true, (18937/62500)⟩, ⟨38, true, (342781/1000000)⟩, ⟨35, true, (426797/1000000)⟩, ⟨34, true, (81371/200000)⟩, ⟨28, true, (73321/250000)⟩, ⟨25, true, (324537/1000000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨358, true, (1997/20000)⟩, ⟨58, true, (241439/1000000)⟩, ⟨256, false, (426839/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨356, true, (23523/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 25, 26, 27, 28, 40, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 88, 89, 93, 94, 96] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [5, 38, 48, 40, 23], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 33, [51, 17, 46, 18, 15], ⟨136, true, (115551/1000000)⟩⟩, ⟨.polynomial 34, [7, 8, 41, 62, 49, 9, 34], ⟨258, true, (22667/125000)⟩⟩, ⟨.polynomial 11, [10, 48, 45, 61, 24, 53, 33], ⟨256, true, (7963/50000)⟩⟩, ⟨.polynomial 35, [46, 13, 25, 53, 61, 1, 35], ⟨128, true, (229339/1000000)⟩⟩, ⟨.polynomial 36, [15, 43, 26, 4, 64, 45, 30], ⟨47, true, (105941/1000000)⟩⟩, ⟨.polynomial 37, [17, 42, 10, 52, 65, 46, 32], ⟨57, true, (1463/15625)⟩⟩, ⟨.polynomial 12, [65, 62, 9], ⟨24, true, (352039/1000000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (352039/1000000)⟩, ⟨57, true, (1463/15625)⟩, ⟨47, true, (105941/1000000)⟩, ⟨128, true, (229339/1000000)⟩, ⟨256, true, (7963/50000)⟩, ⟨258, true, (22667/125000)⟩, ⟨136, true, (115551/1000000)⟩, ⟨247, true, (117531/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 13, [66, 61, 9], ⟨28, true, (295711/1000000)⟩⟩, ⟨.polynomial 38, [65, 12, 26], ⟨35, true, (2181/5000)⟩⟩, ⟨.polynomial 39, [66, 64, 8], ⟨13, true, (301551/1000000)⟩⟩, ⟨.polynomial 40, [5, 4, 51], ⟨45, true, (292573/1000000)⟩⟩, ⟨.polynomial 16, [11, 58, 52], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 41, [31], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 42, [55, 33], ⟨158, true, (21109/100000)⟩⟩, ⟨.polynomial 18, [2, 34], ⟨258, true, (229651/1000000)⟩⟩]
def state7 : List Endpoint := [⟨258, true, (229651/1000000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨245, true, (303531/1000000)⟩, ⟨45, true, (292573/1000000)⟩, ⟨13, true, (301551/1000000)⟩, ⟨35, true, (2181/5000)⟩, ⟨28, true, (295711/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [49, 61, 70, 74, 8, 64], ⟨246, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [50, 62, 71, 75, 8, 12], ⟨268, true, (14083/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [51, 63, 72, 76, 26, 70, 62], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 64, 73, 77, 9, 70, 61], ⟨356, true, (237759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [53, 65, 74, 78, 26, 69, 20], ⟨368, true, (42617/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [54, 66, 75, 79, 9, 8, 62], ⟨456, true, (35897/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [51, 1, 75, 78, 12, 35], ⟨56, true, (109489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [52, 2, 76, 79, 57, 74, 7], ⟨256, false, (207447/500000)⟩⟩]
def state8 : List Endpoint := [⟨256, false, (207447/500000)⟩, ⟨56, true, (109489/1000000)⟩, ⟨456, true, (35897/125000)⟩, ⟨368, true, (42617/250000)⟩, ⟨356, true, (237759/1000000)⟩, ⟨346, true, (115731/500000)⟩, ⟨268, true, (14083/125000)⟩, ⟨246, true, (166611/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [53, 3, 77, 80, 55, 36], ⟨356, false, (577121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [48, 61, 63, 65, 12, 73], ⟨247, true, (58809/500000)⟩⟩, ⟨.polynomial 23, [14, 45], ⟨58, true, (50637/200000)⟩⟩, ⟨.polynomial 24, [33, 58], ⟨358, true, (109967/1000000)⟩⟩, ⟨.polynomial 0, [86, 83, 11], ⟨24, true, (352611/1000000)⟩⟩, ⟨.polynomial 25, [87, 6, 25], ⟨25, true, (361749/1000000)⟩⟩, ⟨.polynomial 26, [88, 83, 12], ⟨28, true, (37333/125000)⟩⟩, ⟨.polynomial 27, [87, 86, 12], ⟨34, true, (208731/500000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (208731/500000)⟩, ⟨28, true, (37333/125000)⟩, ⟨25, true, (361749/1000000)⟩, ⟨24, true, (352611/1000000)⟩, ⟨358, true, (109967/1000000)⟩, ⟨58, true, (50637/200000)⟩, ⟨247, true, (58809/500000)⟩, ⟨356, false, (577121/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨34, true, (208731/500000)⟩, ⟨28, true, (37333/125000)⟩, ⟨25, true, (361749/1000000)⟩, ⟨24, true, (352611/1000000)⟩, ⟨358, true, (109967/1000000)⟩, ⟨58, true, (50637/200000)⟩, ⟨247, true, (58809/500000)⟩, ⟨356, false, (577121/1000000)⟩, ⟨256, false, (207447/500000)⟩, ⟨56, true, (109489/1000000)⟩, ⟨456, true, (35897/125000)⟩, ⟨368, true, (42617/250000)⟩, ⟨356, true, (237759/1000000)⟩, ⟨258, true, (229651/1000000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨45, true, (292573/1000000)⟩, ⟨13, true, (301551/1000000)⟩, ⟨128, true, (229339/1000000)⟩, ⟨256, true, (7963/50000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 20, 21, 27, 28, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 28, [58, 9, 12], ⟨35, true, (55031/125000)⟩⟩, ⟨.polynomial 29, [59, 56, 12], ⟨38, true, (89117/250000)⟩⟩, ⟨.polynomial 30, [8, 51, 45], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 31, [6, 27, 63, 19, 40], ⟨14, true, (130439/500000)⟩⟩, ⟨.polynomial 32, [3, 59, 62, 9, 36], ⟨56, true, (112041/1000000)⟩⟩, ⟨.polynomial 1, [8, 53, 64, 56, 41], ⟨246, true, (83367/500000)⟩⟩, ⟨.polynomial 3, [65, 24, 7, 54, 42], ⟨268, true, (56649/500000)⟩⟩, ⟨.polynomial 43, [61, 26, 60, 4, 27], ⟨235, true, (98513/1000000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (98513/1000000)⟩, ⟨268, true, (56649/500000)⟩, ⟨246, true, (83367/500000)⟩, ⟨56, true, (112041/1000000)⟩, ⟨14, true, (130439/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨38, true, (89117/250000)⟩, ⟨35, true, (55031/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [25, 54, 6, 55, 43], ⟨138, true, (42733/200000)⟩⟩, ⟨.polynomial 6, [6, 50, 60, 52, 35], ⟨247, true, (1838/15625)⟩⟩, ⟨.polynomial 33, [63, 31, 58, 22, 18], ⟨136, true, (29861/250000)⟩⟩, ⟨.polynomial 11, [10, 59, 56, 70, 35, 64, 44], ⟨256, true, (32231/200000)⟩⟩, ⟨.polynomial 35, [57, 13, 36, 64, 29, 25, 46], ⟨128, true, (15827/62500)⟩⟩, ⟨.polynomial 36, [15, 54, 37, 3, 73, 56, 41], ⟨47, true, (55049/500000)⟩⟩, ⟨.polynomial 44, [13, 54, 18, 0, 12, 57, 45], ⟨347, true, (24587/250000)⟩⟩, ⟨.polynomial 37, [18, 54, 11, 64, 75, 58, 44], ⟨57, true, (94697/1000000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (94697/1000000)⟩, ⟨347, true, (24587/250000)⟩, ⟨47, true, (55049/500000)⟩, ⟨128, true, (15827/62500)⟩, ⟨256, true, (32231/200000)⟩, ⟨136, true, (29861/250000)⟩, ⟨247, true, (1838/15625)⟩, ⟨138, true, (42733/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [75, 73, 10], ⟨24, true, (176367/500000)⟩⟩, ⟨.polynomial 13, [76, 72, 10], ⟨28, true, (149649/500000)⟩⟩, ⟨.polynomial 38, [76, 13, 30], ⟨35, true, (1107/2500)⟩⟩, ⟨.polynomial 39, [77, 75, 8], ⟨13, true, (76361/250000)⟩⟩, ⟨.polynomial 40, [6, 4, 63], ⟨45, true, (59559/200000)⟩⟩, ⟨.polynomial 16, [11, 70, 64], ⟨245, true, (18977/62500)⟩⟩, ⟨.polynomial 18, [0, 44], ⟨258, true, (229727/1000000)⟩⟩, ⟨.polynomial 45, [33, 30], ⟨345, true, (62583/500000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (62583/500000)⟩, ⟨258, true, (229727/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨45, true, (59559/200000)⟩, ⟨13, true, (76361/250000)⟩, ⟨35, true, (1107/2500)⟩, ⟨28, true, (149649/500000)⟩, ⟨24, true, (176367/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 46, [0], ⟨135, false, (437417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [61, 73, 81, 84, 8, 76], ⟨246, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [62, 74, 82, 85, 8, 13], ⟨268, true, (118561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [63, 75, 83, 86, 27, 81, 74], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [64, 76, 84, 87, 9, 20, 73], ⟨356, true, (121161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [65, 77, 85, 88, 27, 81, 20], ⟨368, true, (87713/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [66, 78, 86, 89, 9, 8, 74], ⟨456, true, (144159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [63, 1, 86, 89, 12, 36], ⟨56, true, (56227/500000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (56227/500000)⟩, ⟨456, true, (144159/500000)⟩, ⟨368, true, (87713/500000)⟩, ⟨356, true, (121161/500000)⟩, ⟨346, true, (116869/500000)⟩, ⟨268, true, (118561/1000000)⟩, ⟨246, true, (4169/25000)⟩, ⟨135, false, (437417/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨56, true, (56227/500000)⟩, ⟨456, true, (144159/500000)⟩, ⟨368, true, (87713/500000)⟩, ⟨356, true, (121161/500000)⟩, ⟨346, true, (116869/500000)⟩, ⟨268, true, (118561/1000000)⟩, ⟨246, true, (4169/25000)⟩, ⟨135, false, (437417/500000)⟩, ⟨258, true, (229727/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨45, true, (59559/200000)⟩, ⟨13, true, (76361/250000)⟩, ⟨347, true, (24587/250000)⟩, ⟨128, true, (15827/62500)⟩, ⟨256, true, (32231/200000)⟩, ⟨235, true, (98513/1000000)⟩, ⟨38, true, (89117/250000)⟩, ⟨358, true, (109967/1000000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 17, 19, 20, 24, 30, 36, 46, 47, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [31, 2, 54, 57, 36, 15, 8], ⟨256, false, (413991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [32, 3, 55, 58, 34, 18], ⟨356, false, (287743/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [28, 40, 42, 44, 11, 52], ⟨247, true, (23527/200000)⟩⟩, ⟨.polynomial 23, [13, 25], ⟨58, true, (32213/125000)⟩⟩, ⟨.polynomial 24, [20, 37], ⟨358, true, (114357/1000000)⟩⟩, ⟨.polynomial 0, [63, 61, 11], ⟨24, true, (8819/25000)⟩⟩, ⟨.polynomial 26, [64, 60, 11], ⟨28, true, (304561/1000000)⟩⟩, ⟨.polynomial 27, [64, 63, 11], ⟨34, true, (209869/500000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (209869/500000)⟩, ⟨28, true, (304561/1000000)⟩, ⟨24, true, (8819/25000)⟩, ⟨358, true, (114357/1000000)⟩, ⟨58, true, (32213/125000)⟩, ⟨247, true, (23527/200000)⟩, ⟨356, false, (287743/500000)⟩, ⟨256, false, (413991/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [65, 8, 11], ⟨35, true, (13993/31250)⟩⟩, ⟨.polynomial 29, [66, 63, 11], ⟨38, true, (180713/500000)⟩⟩, ⟨.polynomial 30, [7, 58, 52], ⟨245, true, (60727/200000)⟩⟩, ⟨.polynomial 31, [5, 35, 70, 21, 47], ⟨14, true, (5261/20000)⟩⟩, ⟨.polynomial 32, [3, 66, 69, 8, 43], ⟨56, true, (28497/250000)⟩⟩, ⟨.polynomial 1, [7, 60, 71, 63, 48], ⟨246, true, (83383/500000)⟩⟩, ⟨.polynomial 3, [72, 27, 7, 61, 49], ⟨268, true, (11969/100000)⟩⟩, ⟨.polynomial 43, [68, 29, 67, 4, 35], ⟨235, true, (2473/25000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (2473/25000)⟩, ⟨268, true, (11969/100000)⟩, ⟨246, true, (83383/500000)⟩, ⟨56, true, (28497/250000)⟩, ⟨14, true, (5261/20000)⟩, ⟨245, true, (60727/200000)⟩, ⟨38, true, (180713/500000)⟩, ⟨35, true, (13993/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [27, 61, 6, 62, 50], ⟨138, true, (216603/1000000)⟩⟩, ⟨.polynomial 33, [69, 38, 64, 20, 16], ⟨136, true, (12073/100000)⟩⟩, ⟨.polynomial 11, [9, 65, 62, 76, 42, 70, 50], ⟨256, true, (20277/125000)⟩⟩, ⟨.polynomial 35, [63, 12, 43, 70, 30, 27, 52], ⟨128, true, (128567/500000)⟩⟩, ⟨.polynomial 47, [11, 60, 44, 32, 31, 62, 27], ⟨47, true, (27859/250000)⟩⟩, ⟨.polynomial 44, [12, 60, 16, 0, 11, 63, 51], ⟨347, true, (100399/1000000)⟩⟩, ⟨.polynomial 37, [16, 60, 10, 70, 81, 64, 50], ⟨57, true, (94943/1000000)⟩⟩, ⟨.polynomial 12, [81, 79, 9], ⟨24, true, (176383/500000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (176383/500000)⟩, ⟨57, true, (94943/1000000)⟩, ⟨347, true, (100399/1000000)⟩, ⟨47, true, (27859/250000)⟩, ⟨128, true, (128567/500000)⟩, ⟨256, true, (20277/125000)⟩, ⟨136, true, (12073/100000)⟩, ⟨138, true, (216603/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [82, 78, 9], ⟨28, true, (30569/100000)⟩⟩, ⟨.polynomial 38, [82, 12, 28], ⟨35, true, (44931/100000)⟩⟩, ⟨.polynomial 39, [83, 81, 8], ⟨13, true, (30673/100000)⟩⟩, ⟨.polynomial 40, [6, 4, 69], ⟨45, true, (299379/1000000)⟩⟩, ⟨.polynomial 18, [17, 50], ⟨258, true, (229729/1000000)⟩⟩, ⟨.polynomial 45, [30, 27], ⟨345, true, (1009/8000)⟩⟩, ⟨.polynomial 46, [0], ⟨135, false, (6991/8000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [66, 78, 86, 89, 7, 81], ⟨246, true, (166767/1000000)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (166767/1000000)⟩, ⟨135, false, (6991/8000)⟩, ⟨345, true, (1009/8000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨45, true, (299379/1000000)⟩, ⟨13, true, (30673/100000)⟩, ⟨35, true, (44931/100000)⟩, ⟨28, true, (30569/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨246, true, (166767/1000000)⟩, ⟨135, false, (6991/8000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨45, true, (299379/1000000)⟩, ⟨13, true, (30673/100000)⟩, ⟨35, true, (44931/100000)⟩, ⟨28, true, (30569/100000)⟩, ⟨347, true, (100399/1000000)⟩, ⟨128, true, (128567/500000)⟩, ⟨256, true, (20277/125000)⟩, ⟨138, true, (216603/1000000)⟩, ⟨235, true, (2473/25000)⟩, ⟨245, true, (60727/200000)⟩, ⟨38, true, (180713/500000)⟩, ⟨34, true, (209869/500000)⟩, ⟨358, true, (114357/1000000)⟩, ⟨58, true, (32213/125000)⟩, ⟨247, true, (23527/200000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 10, 12, 13, 15, 16, 21, 22, 24, 27, 28, 29, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [35, 47, 54, 57, 6, 8], ⟨268, true, (12077/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [36, 48, 55, 58, 15, 53, 47], ⟨346, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [37, 49, 56, 59, 7, 13, 46], ⟨356, true, (243951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [38, 50, 57, 60, 16, 53, 13], ⟨368, true, (177121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [39, 51, 58, 61, 7, 16, 47], ⟨456, true, (288659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [36, 1, 58, 61, 10, 21], ⟨56, true, (28559/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [37, 2, 59, 62, 42, 17, 8], ⟨256, false, (103481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [38, 3, 60, 63, 40, 22], ⟨356, false, (574777/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, false, (574777/1000000)⟩, ⟨256, false, (103481/250000)⟩, ⟨56, true, (28559/250000)⟩, ⟨456, true, (288659/1000000)⟩, ⟨368, true, (177121/1000000)⟩, ⟨356, true, (243951/1000000)⟩, ⟨346, true, (117113/500000)⟩, ⟨268, true, (12077/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [11, 30], ⟨58, true, (10363/40000)⟩⟩, ⟨.polynomial 24, [22, 42], ⟨358, true, (28987/250000)⟩⟩, ⟨.polynomial 0, [67, 65, 10], ⟨24, true, (352767/1000000)⟩⟩, ⟨.polynomial 26, [68, 64, 10], ⟨28, true, (30677/100000)⟩⟩, ⟨.polynomial 27, [68, 67, 10], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 28, [69, 7, 10], ⟨35, true, (451187/1000000)⟩⟩, ⟨.polynomial 29, [70, 67, 10], ⟨38, true, (363121/1000000)⟩⟩, ⟨.polynomial 31, [4, 39, 73, 18, 51], ⟨14, true, (263693/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (263693/1000000)⟩, ⟨38, true, (363121/1000000)⟩, ⟨35, true, (451187/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨28, true, (30677/100000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨358, true, (28987/250000)⟩, ⟨58, true, (10363/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [2, 69, 72, 7, 47], ⟨56, true, (114761/1000000)⟩⟩, ⟨.polynomial 3, [74, 25, 5, 64, 52], ⟨268, true, (60501/500000)⟩⟩, ⟨.polynomial 43, [70, 27, 69, 30, 38], ⟨235, true, (49573/500000)⟩⟩, ⟨.polynomial 5, [23, 64, 4, 65, 53], ⟨138, true, (217603/1000000)⟩⟩, ⟨.polynomial 33, [71, 41, 67, 17, 13], ⟨136, true, (30279/250000)⟩⟩, ⟨.polynomial 11, [7, 68, 65, 78, 45, 72, 53], ⟨256, true, (20337/125000)⟩⟩, ⟨.polynomial 35, [66, 10, 46, 72, 26, 24, 55], ⟨128, true, (129271/500000)⟩⟩, ⟨.polynomial 47, [9, 63, 47, 30, 27, 65, 24], ⟨47, true, (112713/1000000)⟩⟩]
def state20 : List Endpoint := [⟨47, true, (112713/1000000)⟩, ⟨128, true, (129271/500000)⟩, ⟨256, true, (20337/125000)⟩, ⟨136, true, (30279/250000)⟩, ⟨138, true, (217603/1000000)⟩, ⟨235, true, (49573/500000)⟩, ⟨268, true, (60501/500000)⟩, ⟨56, true, (114761/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [10, 63, 14, 0, 9, 66, 54], ⟨347, true, (1583/15625)⟩⟩, ⟨.polynomial 37, [14, 63, 9, 73, 83, 67, 53], ⟨57, true, (23753/250000)⟩⟩, ⟨.polynomial 13, [83, 79, 8], ⟨28, true, (153501/500000)⟩⟩, ⟨.polynomial 38, [83, 10, 24], ⟨35, true, (7058/15625)⟩⟩, ⟨.polynomial 39, [84, 82, 7], ⟨13, true, (76779/250000)⟩⟩, ⟨.polynomial 40, [5, 3, 71], ⟨45, true, (12029/40000)⟩⟩, ⟨.polynomial 45, [25, 22], ⟨345, true, (63237/500000)⟩⟩, ⟨.polynomial 46, [0], ⟨135, false, (436763/500000)⟩⟩]
def state21 : List Endpoint := [⟨135, false, (436763/500000)⟩, ⟨345, true, (63237/500000)⟩, ⟨45, true, (12029/40000)⟩, ⟨13, true, (76779/250000)⟩, ⟨35, true, (7058/15625)⟩, ⟨28, true, (153501/500000)⟩, ⟨57, true, (23753/250000)⟩, ⟨347, true, (1583/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨135, false, (436763/500000)⟩, ⟨45, true, (12029/40000)⟩, ⟨13, true, (76779/250000)⟩, ⟨35, true, (7058/15625)⟩, ⟨28, true, (153501/500000)⟩, ⟨347, true, (1583/15625)⟩, ⟨128, true, (129271/500000)⟩, ⟨256, true, (20337/125000)⟩, ⟨138, true, (217603/1000000)⟩, ⟨235, true, (49573/500000)⟩, ⟨38, true, (363121/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨358, true, (28987/250000)⟩, ⟨58, true, (10363/40000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked22 : references state21 [0, 2, 3, 4, 5, 7, 9, 10, 12, 13, 17, 19, 21, 22, 23, 34, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [35, 47, 54, 57, 4, 6], ⟨268, true, (60677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [36, 48, 55, 58, 12, 53, 47], ⟨346, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [37, 49, 56, 59, 5, 11, 46], ⟨356, true, (61149/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [38, 50, 57, 60, 13, 53, 11], ⟨368, true, (177699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [39, 51, 58, 61, 5, 20, 47], ⟨456, true, (288947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [36, 1, 58, 61, 8, 19], ⟨56, true, (22969/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [37, 2, 59, 62, 42, 15, 21], ⟨256, false, (6467/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [38, 3, 60, 63, 40, 20], ⟨356, false, (14363/25000)⟩⟩]
def state22 : List Endpoint := [⟨356, false, (14363/25000)⟩, ⟨256, false, (6467/15625)⟩, ⟨56, true, (22969/200000)⟩, ⟨456, true, (288947/1000000)⟩, ⟨368, true, (177699/1000000)⟩, ⟨356, true, (61149/250000)⟩, ⟨346, true, (234331/1000000)⟩, ⟨268, true, (60677/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [9, 30], ⟨58, true, (3253/12500)⟩⟩, ⟨.polynomial 24, [19, 42], ⟨358, true, (29123/250000)⟩⟩, ⟨.polynomial 26, [67, 63, 9], ⟨28, true, (153677/500000)⟩⟩, ⟨.polynomial 27, [67, 66, 9], ⟨34, true, (420331/1000000)⟩⟩, ⟨.polynomial 28, [68, 6, 9], ⟨35, true, (452441/1000000)⟩⟩, ⟨.polynomial 29, [69, 66, 9], ⟨38, true, (363699/1000000)⟩⟩, ⟨.polynomial 31, [26, 38, 72, 15, 50], ⟨14, true, (132119/500000)⟩⟩, ⟨.polynomial 32, [2, 68, 71, 6, 46], ⟨56, true, (115151/1000000)⟩⟩]
def state23 : List Endpoint := [⟨56, true, (115151/1000000)⟩, ⟨14, true, (132119/500000)⟩, ⟨38, true, (363699/1000000)⟩, ⟨35, true, (452441/1000000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨28, true, (153677/500000)⟩, ⟨358, true, (29123/250000)⟩, ⟨58, true, (3253/12500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 3, [73, 22, 5, 63, 51], ⟨268, true, (121429/1000000)⟩⟩, ⟨.polynomial 43, [69, 24, 68, 33, 37], ⟨235, true, (6203/62500)⟩⟩, ⟨.polynomial 5, [20, 63, 4, 64, 52], ⟨138, true, (108969/500000)⟩⟩, ⟨.polynomial 33, [70, 40, 66, 16, 12], ⟨136, true, (121271/1000000)⟩⟩, ⟨.polynomial 11, [7, 67, 64, 77, 44, 71, 52], ⟨256, true, (162873/1000000)⟩⟩, ⟨.polynomial 35, [65, 10, 45, 71, 23, 36, 54], ⟨128, true, (10357/40000)⟩⟩, ⟨.polynomial 47, [9, 62, 46, 27, 24, 64, 22], ⟨47, true, (14153/125000)⟩⟩, ⟨.polynomial 44, [10, 62, 13, 0, 9, 65, 53], ⟨347, true, (25411/250000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (25411/250000)⟩, ⟨47, true, (14153/125000)⟩, ⟨128, true, (10357/40000)⟩, ⟨256, true, (162873/1000000)⟩, ⟨136, true, (121271/1000000)⟩, ⟨138, true, (108969/500000)⟩, ⟨235, true, (6203/62500)⟩, ⟨268, true, (121429/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [36, 62, 9, 72, 82, 66, 52], ⟨57, true, (9507/100000)⟩⟩, ⟨.polynomial 13, [82, 78, 8], ⟨28, true, (307429/1000000)⟩⟩, ⟨.polynomial 38, [82, 10, 23], ⟨35, true, (452747/1000000)⟩⟩, ⟨.polynomial 39, [83, 81, 7], ⟨13, true, (307271/1000000)⟩⟩, ⟨.polynomial 40, [5, 3, 70], ⟨45, true, (150647/500000)⟩⟩, ⟨.polynomial 45, [24, 21], ⟨345, true, (126673/1000000)⟩⟩, ⟨.polynomial 46, [0], ⟨135, false, (873327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [66, 78, 85, 88, 5, 9], ⟨268, true, (121527/1000000)⟩⟩]
def state25 : List Endpoint := [⟨268, true, (121527/1000000)⟩, ⟨135, false, (873327/1000000)⟩, ⟨345, true, (126673/1000000)⟩, ⟨45, true, (150647/500000)⟩, ⟨13, true, (307271/1000000)⟩, ⟨35, true, (452747/1000000)⟩, ⟨28, true, (307429/1000000)⟩, ⟨57, true, (9507/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨268, true, (121527/1000000)⟩, ⟨135, false, (873327/1000000)⟩, ⟨45, true, (150647/500000)⟩, ⟨13, true, (307271/1000000)⟩, ⟨35, true, (452747/1000000)⟩, ⟨347, true, (25411/250000)⟩, ⟨128, true, (10357/40000)⟩, ⟨256, true, (162873/1000000)⟩, ⟨138, true, (108969/500000)⟩, ⟨235, true, (6203/62500)⟩, ⟨38, true, (363699/1000000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨358, true, (29123/250000)⟩, ⟨58, true, (3253/12500)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 4, 5, 8, 10, 11, 13, 14, 18, 20, 22, 23, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [35, 47, 54, 57, 11, 52, 46], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [36, 48, 55, 58, 5, 10, 45], ⟨356, true, (61219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [37, 49, 56, 59, 12, 52, 10], ⟨368, true, (35579/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [38, 50, 57, 60, 5, 19, 46], ⟨456, true, (289069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [35, 1, 57, 60, 8, 17], ⟨56, true, (115201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [36, 2, 58, 61, 41, 14, 20], ⟨256, false, (413871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [37, 3, 59, 62, 39, 18], ⟨356, false, (17951/31250)⟩⟩, ⟨.polynomial 23, [9, 29], ⟨58, true, (65183/250000)⟩⟩]
def state26 : List Endpoint := [⟨58, true, (65183/250000)⟩, ⟨356, false, (17951/31250)⟩, ⟨256, false, (413871/1000000)⟩, ⟨56, true, (115201/1000000)⟩, ⟨456, true, (289069/1000000)⟩, ⟨368, true, (35579/200000)⟩, ⟨356, true, (61219/250000)⟩, ⟨346, true, (234353/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 24, [18, 41], ⟨358, true, (116677/1000000)⟩⟩, ⟨.polynomial 26, [66, 62, 9], ⟨28, true, (307527/1000000)⟩⟩, ⟨.polynomial 27, [66, 65, 9], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 28, [67, 6, 9], ⟨35, true, (453077/1000000)⟩⟩, ⟨.polynomial 29, [68, 65, 9], ⟨38, true, (72779/200000)⟩⟩, ⟨.polynomial 31, [27, 37, 71, 15, 49], ⟨14, true, (66117/250000)⟩⟩, ⟨.polynomial 32, [2, 67, 70, 6, 45], ⟨56, true, (57667/500000)⟩⟩, ⟨.polynomial 3, [72, 21, 5, 62, 50], ⟨268, true, (30387/250000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (30387/250000)⟩, ⟨56, true, (57667/500000)⟩, ⟨14, true, (66117/250000)⟩, ⟨38, true, (72779/200000)⟩, ⟨35, true, (453077/1000000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨28, true, (307527/1000000)⟩, ⟨358, true, (116677/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [68, 23, 67, 32, 36], ⟨235, true, (19857/200000)⟩⟩, ⟨.polynomial 5, [20, 62, 4, 63, 51], ⟨138, true, (109027/500000)⟩⟩, ⟨.polynomial 33, [69, 39, 65, 16, 12], ⟨136, true, (121339/1000000)⟩⟩, ⟨.polynomial 11, [7, 66, 63, 76, 43, 70, 51], ⟨256, true, (162963/1000000)⟩⟩, ⟨.polynomial 35, [64, 10, 44, 70, 23, 35, 53], ⟨128, true, (5181/20000)⟩⟩, ⟨.polynomial 47, [9, 61, 45, 26, 24, 63, 22], ⟨47, true, (709/6250)⟩⟩, ⟨.polynomial 44, [10, 61, 13, 0, 9, 64, 52], ⟨347, true, (20357/200000)⟩⟩, ⟨.polynomial 37, [37, 61, 9, 71, 81, 65, 51], ⟨57, true, (47547/500000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (47547/500000)⟩, ⟨347, true, (20357/200000)⟩, ⟨47, true, (709/6250)⟩, ⟨128, true, (5181/20000)⟩, ⟨256, true, (162963/1000000)⟩, ⟨136, true, (121339/1000000)⟩, ⟨138, true, (109027/500000)⟩, ⟨235, true, (19857/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [81, 77, 8], ⟨28, true, (76887/250000)⟩⟩, ⟨.polynomial 38, [81, 10, 23], ⟨35, true, (45321/100000)⟩⟩, ⟨.polynomial 39, [82, 80, 7], ⟨13, true, (307339/1000000)⟩⟩, ⟨.polynomial 40, [5, 3, 69], ⟨45, true, (150767/500000)⟩⟩, ⟨.polynomial 45, [24, 21], ⟨345, true, (126751/1000000)⟩⟩, ⟨.polynomial 46, [0], ⟨135, false, (873249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [65, 77, 84, 87, 5, 9], ⟨268, true, (6079/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [66, 78, 85, 88, 20, 83, 77], ⟨346, true, (117179/500000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (117179/500000)⟩, ⟨268, true, (6079/50000)⟩, ⟨135, false, (873249/1000000)⟩, ⟨345, true, (126751/1000000)⟩, ⟨45, true, (150767/500000)⟩, ⟨13, true, (307339/1000000)⟩, ⟨35, true, (45321/100000)⟩, ⟨28, true, (76887/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨346, true, (117179/500000)⟩, ⟨268, true, (6079/50000)⟩, ⟨135, false, (873249/1000000)⟩, ⟨45, true, (150767/500000)⟩, ⟨13, true, (307339/1000000)⟩, ⟨35, true, (45321/100000)⟩, ⟨347, true, (20357/200000)⟩, ⟨128, true, (5181/20000)⟩, ⟨256, true, (162963/1000000)⟩, ⟨138, true, (109027/500000)⟩, ⟨235, true, (19857/200000)⟩, ⟨38, true, (72779/200000)⟩, ⟨358, true, (116677/1000000)⟩, ⟨58, true, (65183/250000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 4, 5, 6, 9, 11, 12, 14, 15, 19, 23, 24, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [35, 47, 54, 57, 5, 10, 44], ⟨356, true, (61249/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [36, 48, 55, 58, 12, 51, 10], ⟨368, true, (88981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [37, 49, 56, 59, 5, 18, 45], ⟨456, true, (289121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [34, 1, 56, 59, 8, 16], ⟨56, true, (23071/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [35, 2, 57, 60, 40, 14, 19], ⟨256, false, (82773/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [36, 3, 58, 61, 38, 17], ⟨356, false, (287201/500000)⟩⟩, ⟨.polynomial 23, [9, 28], ⟨58, true, (13047/50000)⟩⟩, ⟨.polynomial 24, [18, 40], ⟨358, true, (5837/50000)⟩⟩]
def state30 : List Endpoint := [⟨358, true, (5837/50000)⟩, ⟨58, true, (13047/50000)⟩, ⟨356, false, (287201/500000)⟩, ⟨256, false, (82773/200000)⟩, ⟨56, true, (23071/200000)⟩, ⟨456, true, (289121/1000000)⟩, ⟨368, true, (88981/500000)⟩, ⟨356, true, (61249/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [65, 61, 9], ⟨28, true, (15379/50000)⟩⟩, ⟨.polynomial 27, [65, 64, 9], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 28, [66, 6, 9], ⟨35, true, (453351/1000000)⟩⟩, ⟨.polynomial 29, [67, 64, 9], ⟨38, true, (181981/500000)⟩⟩, ⟨.polynomial 31, [26, 36, 70, 15, 48], ⟨14, true, (52913/200000)⟩⟩, ⟨.polynomial 32, [2, 66, 69, 6, 44], ⟨56, true, (28853/250000)⟩⟩, ⟨.polynomial 3, [71, 21, 5, 61, 49], ⟨268, true, (121587/1000000)⟩⟩, ⟨.polynomial 43, [67, 23, 66, 31, 35], ⟨235, true, (19861/200000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (19861/200000)⟩, ⟨268, true, (121587/1000000)⟩, ⟨56, true, (28853/250000)⟩, ⟨14, true, (52913/200000)⟩, ⟨38, true, (181981/500000)⟩, ⟨35, true, (453351/1000000)⟩, ⟨34, true, (210179/500000)⟩, ⟨28, true, (15379/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 5, [20, 61, 4, 62, 50], ⟨138, true, (13631/62500)⟩⟩, ⟨.polynomial 33, [68, 38, 64, 16, 12], ⟨136, true, (15171/125000)⟩⟩, ⟨.polynomial 11, [7, 65, 62, 75, 42, 69, 50], ⟨256, true, (163001/1000000)⟩⟩, ⟨.polynomial 35, [63, 10, 43, 69, 23, 34, 52], ⟨128, true, (259093/1000000)⟩⟩, ⟨.polynomial 47, [9, 60, 44, 26, 24, 62, 22], ⟨47, true, (28383/250000)⟩⟩, ⟨.polynomial 44, [10, 60, 13, 0, 9, 63, 51], ⟨347, true, (101841/1000000)⟩⟩, ⟨.polynomial 37, [36, 60, 9, 70, 80, 64, 50], ⟨57, true, (1486/15625)⟩⟩, ⟨.polynomial 13, [80, 76, 8], ⟨28, true, (307587/1000000)⟩⟩]
def state32 : List Endpoint := [⟨28, true, (307587/1000000)⟩, ⟨57, true, (1486/15625)⟩, ⟨347, true, (101841/1000000)⟩, ⟨47, true, (28383/250000)⟩, ⟨128, true, (259093/1000000)⟩, ⟨256, true, (163001/1000000)⟩, ⟨136, true, (15171/125000)⟩, ⟨138, true, (13631/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [80, 10, 23], ⟨35, true, (14169/31250)⟩⟩, ⟨.polynomial 39, [81, 79, 7], ⟨13, true, (38421/125000)⟩⟩, ⟨.polynomial 40, [5, 3, 68], ⟨45, true, (75409/250000)⟩⟩, ⟨.polynomial 45, [24, 21], ⟨345, true, (126783/1000000)⟩⟩, ⟨.polynomial 46, [0], ⟨135, false, (873217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [64, 76, 83, 86, 5, 9], ⟨268, true, (121597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [65, 77, 84, 87, 20, 82, 76], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 78, 85, 88, 6, 15, 75], ⟨356, true, (4901/20000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (4901/20000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨268, true, (121597/1000000)⟩, ⟨135, false, (873217/1000000)⟩, ⟨345, true, (126783/1000000)⟩, ⟨45, true, (75409/250000)⟩, ⟨13, true, (38421/125000)⟩, ⟨35, true, (14169/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨356, true, (4901/20000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨268, true, (121597/1000000)⟩, ⟨135, false, (873217/1000000)⟩, ⟨45, true, (75409/250000)⟩, ⟨13, true, (38421/125000)⟩, ⟨35, true, (14169/31250)⟩, ⟨347, true, (101841/1000000)⟩, ⟨128, true, (259093/1000000)⟩, ⟨256, true, (163001/1000000)⟩, ⟨138, true, (13631/62500)⟩, ⟨38, true, (181981/500000)⟩, ⟨58, true, (13047/50000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨246, false, (436973/1000000)⟩, ⟨156, true, (36889/125000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 5, 6, 7, 10, 12, 13, 15, 20, 25, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [33, 44, 51, 54, 11, 47, 10], ⟨368, true, (35597/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [30, 0, 51, 54, 7, 13], ⟨56, true, (115421/1000000)⟩⟩, ⟨.polynomial 23, [6, 23], ⟨58, true, (65257/250000)⟩⟩, ⟨.polynomial 26, [57, 53, 5], ⟨28, true, (307597/1000000)⟩⟩, ⟨.polynomial 27, [57, 56, 5], ⟨34, true, (420359/1000000)⟩⟩, ⟨.polynomial 28, [58, 3, 5], ⟨35, true, (453471/1000000)⟩⟩, ⟨.polynomial 29, [59, 56, 5], ⟨38, true, (72797/200000)⟩⟩, ⟨.polynomial 31, [20, 30, 62, 11, 41], ⟨14, true, (132303/500000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (132303/500000)⟩, ⟨38, true, (72797/200000)⟩, ⟨35, true, (453471/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨28, true, (307597/1000000)⟩, ⟨58, true, (65257/250000)⟩, ⟨56, true, (115421/1000000)⟩, ⟨368, true, (35597/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [2, 58, 61, 5, 37], ⟨56, true, (23089/200000)⟩⟩, ⟨.polynomial 3, [63, 17, 5, 53, 42], ⟨268, true, (121599/1000000)⟩⟩, ⟨.polynomial 43, [59, 19, 58, 25, 29], ⟨235, true, (99313/1000000)⟩⟩, ⟨.polynomial 5, [16, 53, 4, 54, 43], ⟨138, true, (218111/1000000)⟩⟩, ⟨.polynomial 35, [53, 8, 35, 59, 17, 26, 43], ⟨128, true, (259109/1000000)⟩⟩, ⟨.polynomial 47, [7, 51, 36, 20, 18, 53, 16], ⟨47, true, (11357/100000)⟩⟩, ⟨.polynomial 37, [27, 50, 6, 59, 69, 54, 41], ⟨57, true, (95109/1000000)⟩⟩, ⟨.polynomial 13, [69, 65, 5], ⟨28, true, (307599/1000000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (307599/1000000)⟩, ⟨57, true, (95109/1000000)⟩, ⟨47, true, (11357/100000)⟩, ⟨128, true, (259109/1000000)⟩, ⟨138, true, (218111/1000000)⟩, ⟨235, true, (99313/1000000)⟩, ⟨268, true, (121599/1000000)⟩, ⟨56, true, (23089/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [69, 7, 16], ⟨35, true, (90699/200000)⟩⟩, ⟨.polynomial 40, [3, 2, 57], ⟨45, true, (301679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [51, 62, 69, 72, 2, 5], ⟨268, true, (121603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 63, 70, 73, 2, 8, 60], ⟨356, true, (245073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [53, 64, 71, 74, 13, 67, 8], ⟨368, true, (177993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [50, 0, 71, 74, 4, 18], ⟨56, true, (115449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [51, 1, 72, 75, 56, 11, 36], ⟨256, false, (413861/1000000)⟩⟩, ⟨.polynomial 23, [5, 44], ⟨58, true, (52213/200000)⟩⟩]
def state36 : List Endpoint := [⟨58, true, (52213/200000)⟩, ⟨256, false, (413861/1000000)⟩, ⟨56, true, (115449/1000000)⟩, ⟨368, true, (177993/1000000)⟩, ⟨356, true, (245073/1000000)⟩, ⟨268, true, (121603/1000000)⟩, ⟨45, true, (301679/1000000)⟩, ⟨35, true, (90699/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨58, true, (52213/200000)⟩, ⟨256, false, (413861/1000000)⟩, ⟨56, true, (115449/1000000)⟩, ⟨368, true, (177993/1000000)⟩, ⟨356, true, (245073/1000000)⟩, ⟨268, true, (121603/1000000)⟩, ⟨45, true, (301679/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨158, true, (21109/100000)⟩, ⟨149, true, (1/5)⟩, ⟨156, true, (36889/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 19, 37, 38, 40, 41, 42, 44, 46, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [40, 37, 5], ⟨28, true, (307603/1000000)⟩⟩, ⟨.polynomial 28, [40, 3, 5], ⟨35, true, (226761/500000)⟩⟩, ⟨.polynomial 29, [41, 39, 5], ⟨38, true, (363993/1000000)⟩⟩, ⟨.polynomial 31, [11, 18, 44, 9, 26], ⟨14, true, (264623/1000000)⟩⟩, ⟨.polynomial 32, [2, 41, 43, 4, 24], ⟨56, true, (115459/1000000)⟩⟩, ⟨.polynomial 48, [12, 33, 11, 36, 23], ⟨48, true, (116663/1000000)⟩⟩, ⟨.polynomial 33, [42, 19, 38, 10, 7], ⟨136, true, (60693/500000)⟩⟩, ⟨.polynomial 11, [5, 39, 37, 47, 22, 43, 28], ⟨256, true, (6521/40000)⟩⟩]
def state37 : List Endpoint := [⟨256, true, (6521/40000)⟩, ⟨136, true, (60693/500000)⟩, ⟨48, true, (116663/1000000)⟩, ⟨56, true, (115459/1000000)⟩, ⟨14, true, (264623/1000000)⟩, ⟨38, true, (363993/1000000)⟩, ⟨35, true, (226761/500000)⟩, ⟨28, true, (307603/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [17, 46, 8, 40, 7, 21, 31], ⟨168, true, (197711/1000000)⟩⟩, ⟨.polynomial 50, [49, 4, 1], ⟨25, true, (92871/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,8, true⟩, [32, 42, 48, 50, 4, 44, 26], ⟨468, true, (102509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [33, 43, 49, 51, 11, 20, 22], ⟨568, true, (225813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [31, 41, 45, 22, 53, 8, 27], ⟨17, true, (269011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [30, 38, 40, 42, 21, 3, 54], ⟨27, true, (152931/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 39, 41, 43, 3, 2, 5], ⟨678, true, (68907/500000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (68907/500000)⟩, ⟨27, true, (152931/500000)⟩, ⟨17, true, (269011/1000000)⟩, ⟨568, true, (225813/1000000)⟩, ⟨468, true, (102509/1000000)⟩, ⟨25, true, (92871/250000)⟩, ⟨168, true, (197711/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-363993/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-116663/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-102509/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-60693/500000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-152931/500000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-269011/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-68907/500000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor27 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (363993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((363993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (116663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((116663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (102509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((102509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (60693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((60693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (152931/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((152931/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (269011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((269011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (68907/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((68907/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((201981/1000000),(48971/125000)), ((370523/1000000),(31657/55000)), ((151977/250000),(5073/6250)), ((281757/500000),(820163/1000000)), ((454523/1000000),(5073/6250)), ((76029/125000),(43243/50000)), ((31/251),(8421/25000)), ((201981/1000000),(48857/125000)), ((99489/200000),(863769/1000000)), ((629411/1000000),(220/251)), ((162481/200000),1), ((13053/40000),(31657/55000)), ((140297/1000000),(114859/200000)), ((38477/50000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((266049/500000),(220/251)), ((237033/500000),(220/251)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((355493/500000),1), ((13053/40000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,11,true,(13053/40000)⟩, ⟨2,3,true,(110747/250000)⟩, ⟨3,2,true,(266049/500000)⟩, ⟨4,3,true,(237033/500000)⟩, ⟨4,10,true,(355493/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((266049/500000),(415481/500000)), ((131271/250000),(820163/1000000)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(815927/1000000)), ((201981/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((162481/200000),1), ((13053/40000),(31657/55000)), ((31/251),(31657/55000)), ((38477/50000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(415481/500000)⟩, ⟨5,3,true,(131271/250000)⟩, ⟨5,10,true,(162481/200000)⟩, ⟨6,3,false,(820163/1000000)⟩, ⟨7,13,true,(760373/1000000)⟩, ⟨8,13,true,(38477/50000)⟩, ⟨9,7,true,(201981/1000000)⟩, ⟨10,6,false,(815927/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((266049/500000),(415481/500000)), ((131271/250000),(820163/1000000)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(62623/125000)), ((201981/1000000),(48857/125000)), ((357257/1000000),(863769/1000000)), ((629411/1000000),(220/251)), ((162481/200000),1), ((13053/40000),(31657/55000)), ((31/251),(31657/55000)), ((38477/50000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(62623/125000)⟩, ⟨11,7,false,(300071/500000)⟩, ⟨12,9,true,(36313/125000)⟩, ⟨13,8,false,(863769/1000000)⟩, ⟨14,8,true,(357257/1000000)⟩, ⟨15,9,true,(370547/1000000)⟩, ⟨16,9,true,(629411/1000000)⟩, ⟨17,7,false,(48857/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((201981/1000000),(48971/125000)), ((370523/1000000),(31657/55000)), ((151977/250000),(5073/6250)), ((281757/500000),(820163/1000000)), ((23343/55000),(5073/6250)), ((76029/125000),(220/251)), ((31/251),(8421/25000)), ((201981/1000000),(48857/125000)), ((99489/200000),(863769/1000000)), ((629411/1000000),(220/251)), ((162481/200000),1), ((13053/40000),(31657/55000)), ((31/251),(31657/55000)), ((38477/50000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(8421/25000)⟩, ⟨19,8,true,(99489/200000)⟩, ⟨20,4,false,(415481/500000)⟩, ⟨21,0,true,(201981/1000000)⟩, ⟨21,2,true,(151977/250000)⟩, ⟨22,2,false,(5073/6250)⟩, ⟨22,3,true,(281757/500000)⟩, ⟨23,4,false,(5073/6250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨24,5,false,(43243/50000)⟩, ⟨24,12,false,(114859/200000)⟩, ⟨25,12,true,(140297/1000000)⟩, ⟨26,4,true,(454523/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor27.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor27 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBFP hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact coordinate_false p hs hstate38

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpppp
