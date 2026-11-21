module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the RE/SH route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmmmm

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

open UpperSigns.RE_SH (base)

def facts : List SFact := [Bracket.fact (7,5,8) false, Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb11 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,8) true) :: tb8
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  have hf11 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht11 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht11 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb12 := (Bracket.fact (8,9,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb13 := (Bracket.fact (8,9,6) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false), (⟨7,0,5,8,9⟩, Bracket.fact (7,5,8) false)]) ht13 (by decide +kernel)
  exact ht16

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(1,[34, 468]), (-1,[46, 348]), (-1,[48, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(-1,[14, 478]), (-1,[47, 148]), (1,[48, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,4,5,8,9⟩
def clause : Clause := [[(-1,[145, 189]), (-1,[148, 159]), (1,[149, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(1,[146, 178]), (-1,[147, 168]), (-1,[148, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(-1,[147, 678]), (1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(-1,[48, 178]), (-1,[18, 478]), (1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (1,[68, 478]), (-1,[78, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,4,1,6,7⟩
def clause : Clause := [[(-1,[148, 678]), (-1,[468, 178]), (1,[478, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 1 6 0 4 7 8
def clause : Clause := [[(-1,[47, 168]), (-1,[478, 16]), (1,[78, 146]), (-1,[48, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 9 0 4 7 8
def clause : Clause := [[(-1,[47, 189]), (-1,[478, 19]), (-1,[78, 149]), (1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 4 1 8
def clause : Clause := [[(-1,[14, 678]), (1,[148, 67]), (-1,[18, 467]), (-1,[48, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 0 3 4 6
def clause : Clause := [[(-1,[34, 678]), (-1,[346, 78]), (-1,[46, 378]), (1,[36, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportQuad (4,0,2,3) [6, 7] true 1
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportQuad (8,4,1,0) [6, 7] true 2
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportQuad (4,8,0,1) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 4 1 6 7 8
def clause : Clause := [[(-1,[167, 48]), (-1,[678, 14]), (1,[178, 46]), (-1,[168, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [[(-1,[134, 678]), (-1,[146, 378]), (1,[136, 478]), (-1,[346, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(1,[16, 178]), (-1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(1,[36, 468]), (-1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(-1,[46, 678]), (-1,[67, 468]), (1,[68, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (-1,[17, 467]), (1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,0,2,3) [6, 7] true 1 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (8,4,1,0) [6, 7] true 2 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (4,8,0,1) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 37, 31], ⟨478, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [3, 19, 15], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [4, 23, 19], ⟨178, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [48, 39, 47, 44, 12], ⟨28, true, (94699/1000000)⟩⟩, ⟨.polynomial 4, [47, 40, 0, 43, 14], ⟨18, true, (53151/500000)⟩⟩, ⟨.polynomial 5, [45, 0, 41, 40, 12], ⟨14, true, (46561/500000)⟩⟩, ⟨.polynomial 6, [36, 31, 35, 33, 12], ⟨138, true, (110897/1000000)⟩⟩, ⟨.polynomial 7, [45, 32, 43, 33, 16], ⟨468, true, (107811/1000000)⟩⟩]
def state0 : List Endpoint := [⟨468, true, (107811/1000000)⟩, ⟨138, true, (110897/1000000)⟩, ⟨14, true, (46561/500000)⟩, ⟨18, true, (53151/500000)⟩, ⟨28, true, (94699/1000000)⟩, ⟨178, false, (380989/1000000)⟩, ⟨146, false, (566989/1000000)⟩, ⟨478, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 25, 45, 28, 16], ⟨147, true, (60109/500000)⟩⟩, ⟨.polynomial 9, [4, 28, 41, 29, 9], ⟨14, true, (53933/500000)⟩⟩, ⟨.polynomial 10, [40, 30, 38, 3, 14], ⟨128, true, (25467/200000)⟩⟩, ⟨.polynomial 11, [33, 24, 31, 27, 12], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 12, [3, 26, 32, 27, 10], ⟨178, true, (133551/1000000)⟩⟩, ⟨.polynomial 13, [4, 25, 30, 28, 10], ⟨467, true, (97449/1000000)⟩⟩, ⟨.polynomial 14, [50, 1, 9, 31, 16], ⟨78, true, (40619/250000)⟩⟩, ⟨.polynomial 15, [51, 27, 0, 7, 14], ⟨68, true, (144727/1000000)⟩⟩]
def state1 : List Endpoint := [⟨68, true, (144727/1000000)⟩, ⟨78, true, (40619/250000)⟩, ⟨467, true, (97449/1000000)⟩, ⟨178, true, (133551/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨128, true, (25467/200000)⟩, ⟨14, true, (53933/500000)⟩, ⟨147, true, (60109/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 36, 5, 41, 21], ⟨138, true, (23147/200000)⟩⟩, ⟨.polynomial 17, [37, 29, 9, 4, 16], ⟨168, true, (139227/1000000)⟩⟩, ⟨.polynomial 18, [55, 0, 35, 52, 54, 33, 16], ⟨78, true, (5701/31250)⟩⟩, ⟨.polynomial 19, [56, 32, 36, 51, 0, 7, 27], ⟨179, true, (48747/500000)⟩⟩, ⟨.polynomial 20, [10, 32, 15, 6, 56, 35, 22], ⟨67, true, (56397/500000)⟩⟩, ⟨.polynomial 21, [63, 33, 47, 2, 59, 44, 20], ⟨36, true, (94759/500000)⟩⟩, ⟨.polynomial 22, [59, 1, 8], ⟨46, true, (303243/1000000)⟩⟩, ⟨.polynomial 23, [31, 7, 15], ⟨46, false, (500451/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, false, (500451/1000000)⟩, ⟨46, true, (303243/1000000)⟩, ⟨36, true, (94759/500000)⟩, ⟨67, true, (56397/500000)⟩, ⟨179, true, (48747/500000)⟩, ⟨78, true, (5701/31250)⟩, ⟨168, true, (139227/1000000)⟩, ⟨138, true, (23147/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨46, false, (500451/1000000)⟩, ⟨46, true, (303243/1000000)⟩, ⟨36, true, (94759/500000)⟩, ⟨67, true, (56397/500000)⟩, ⟨179, true, (48747/500000)⟩, ⟨168, true, (139227/1000000)⟩, ⟨138, true, (23147/200000)⟩, ⟨68, true, (144727/1000000)⟩, ⟨467, true, (97449/1000000)⟩, ⟨468, true, (107811/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 6, 7, 8, 10, 16, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 39, 44, 48, 49, 50, 51, 52, 53, 56, 57, 60, 61, 66, 67, 68, 69] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 9, 5], ⟨146, false, (505951/1000000)⟩⟩, ⟨.polynomial 25, [9, 10, 21], ⟨478, true, (14913/50000)⟩⟩, ⟨.polynomial 26, [23, 6, 21], ⟨169, true, (141747/500000)⟩⟩, ⟨.polynomial 27, [36, 21], ⟨234, true, (130401/1000000)⟩⟩, ⟨.polynomial 28, [37, 20], ⟨38, true, (5571/50000)⟩⟩, ⟨.polynomial 29, [36, 16], ⟨18, true, (5571/50000)⟩⟩, ⟨.polynomial 30, [28, 22], ⟨14, true, (5571/50000)⟩⟩, ⟨.polynomial 31, [4, 6], ⟨149, true, (35821/250000)⟩⟩]
def state3 : List Endpoint := [⟨149, true, (35821/250000)⟩, ⟨14, true, (5571/50000)⟩, ⟨18, true, (5571/50000)⟩, ⟨38, true, (5571/50000)⟩, ⟨234, true, (130401/1000000)⟩, ⟨169, true, (141747/500000)⟩, ⟨478, true, (14913/50000)⟩, ⟨146, false, (505951/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4], ⟨123, true, (130401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [26, 34, 10, 11, 40, 33], ⟨468, true, (110497/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [10, 18, 13, 42, 41, 17], ⟨78, true, (183311/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [11, 19, 14, 43, 40, 3, 8], ⟨179, true, (139733/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,1, false⟩, [28, 10, 1, 44, 5, 34], ⟨147, true, (16231/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 1,8, true⟩, [29, 11, 2, 45, 7, 24], ⟨178, false, (63519/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,8, false⟩, [13, 35, 22, 1, 45, 8, 21], ⟨78, true, (227053/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [14, 36, 23, 2, 39, 21, 38], ⟨378, true, (48689/500000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (48689/500000)⟩, ⟨78, true, (227053/1000000)⟩, ⟨178, false, (63519/200000)⟩, ⟨147, true, (16231/125000)⟩, ⟨179, true, (139733/1000000)⟩, ⟨78, true, (183311/1000000)⟩, ⟨468, true, (110497/1000000)⟩, ⟨123, true, (130401/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [15, 37, 24, 3, 38, 21], ⟨178, true, (163297/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [28, 0, 15, 4, 28], ⟨478, false, (114961/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [0, 38, 8, 26, 11, 48, 12], ⟨16, true, (25157/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [1, 39, 9, 27, 50, 4], ⟨68, true, (38983/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [2, 40, 10, 28, 42, 3], ⟨168, true, (35919/200000)⟩⟩, ⟨.polynomial 33, [37, 1, 11], ⟨46, false, (447577/1000000)⟩⟩, ⟨.polynomial 0, [38, 54, 7], ⟨478, false, (54117/125000)⟩⟩, ⟨.polynomial 34, [10, 31, 44], ⟨146, true, (320297/1000000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (320297/1000000)⟩, ⟨478, false, (54117/125000)⟩, ⟨46, false, (447577/1000000)⟩, ⟨168, true, (35919/200000)⟩, ⟨68, true, (38983/200000)⟩, ⟨16, true, (25157/250000)⟩, ⟨478, false, (114961/250000)⟩, ⟨178, true, (163297/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 1, [35, 14, 3], ⟨146, false, (462897/1000000)⟩⟩, ⟨.polynomial 35, [33, 15, 45], ⟨478, true, (150473/500000)⟩⟩, ⟨.polynomial 36, [47, 14, 45], ⟨169, true, (325733/1000000)⟩⟩, ⟨.polynomial 37, [63, 20, 61, 60, 45], ⟨13, true, (27139/250000)⟩⟩, ⟨.polynomial 3, [64, 59, 63, 23, 45], ⟨28, true, (3929/40000)⟩⟩, ⟨.polynomial 6, [20, 53, 57, 55, 44], ⟨138, true, (116167/1000000)⟩⟩, ⟨.polynomial 8, [23, 4, 62, 52, 46], ⟨147, true, (26049/200000)⟩⟩, ⟨.polynomial 9, [25, 23, 60, 53, 41], ⟨14, true, (29169/250000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (29169/250000)⟩, ⟨147, true, (26049/200000)⟩, ⟨138, true, (116167/1000000)⟩, ⟨28, true, (3929/40000)⟩, ⟨13, true, (27139/250000)⟩, ⟨169, true, (325733/1000000)⟩, ⟨478, true, (150473/500000)⟩, ⟨146, false, (462897/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [23, 54, 59, 2, 45], ⟨128, true, (159501/1000000)⟩⟩, ⟨.polynomial 12, [2, 12, 55, 54, 8], ⟨178, true, (189963/1000000)⟩⟩, ⟨.polynomial 13, [3, 54, 8, 55, 20], ⟨467, true, (126263/1000000)⟩⟩, ⟨.polynomial 38, [6, 59, 66, 63, 49], ⟨38, true, (111633/1000000)⟩⟩, ⟨.polynomial 15, [67, 56, 21, 26, 13], ⟨68, true, (207029/1000000)⟩⟩, ⟨.polynomial 16, [65, 59, 4, 61, 51], ⟨138, true, (120267/1000000)⟩⟩, ⟨.polynomial 17, [60, 58, 28, 4, 15], ⟨168, true, (197563/1000000)⟩⟩, ⟨.polynomial 39, [60, 70, 59, 7, 0, 71, 17], ⟨178, true, (209497/1000000)⟩⟩]
def state7 : List Endpoint := [⟨178, true, (209497/1000000)⟩, ⟨168, true, (197563/1000000)⟩, ⟨138, true, (120267/1000000)⟩, ⟨68, true, (207029/1000000)⟩, ⟨38, true, (111633/1000000)⟩, ⟨467, true, (126263/1000000)⟩, ⟨178, true, (189963/1000000)⟩, ⟨128, true, (159501/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨178, true, (209497/1000000)⟩, ⟨168, true, (197563/1000000)⟩, ⟨138, true, (120267/1000000)⟩, ⟨68, true, (207029/1000000)⟩, ⟨38, true, (111633/1000000)⟩, ⟨467, true, (126263/1000000)⟩, ⟨14, true, (29169/250000)⟩, ⟨147, true, (26049/200000)⟩, ⟨13, true, (27139/250000)⟩, ⟨169, true, (325733/1000000)⟩, ⟨478, true, (150473/500000)⟩, ⟨146, false, (462897/1000000)⟩, ⟨146, true, (320297/1000000)⟩, ⟨478, false, (54117/125000)⟩, ⟨16, true, (25157/250000)⟩, ⟨378, true, (48689/500000)⟩, ⟨468, true, (110497/1000000)⟩, ⟨18, true, (5571/50000)⟩, ⟨46, true, (303243/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 16, 17, 21, 24, 30, 34, 41, 51, 52, 53, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [35, 1, 10, 14, 34, 26, 11], ⟨78, true, (3821/15625)⟩⟩, ⟨.polynomial 20, [7, 26, 18, 6, 35, 27, 20], ⟨67, true, (14851/125000)⟩⟩, ⟨.polynomial 21, [38, 27, 32, 1, 20, 17, 15], ⟨36, true, (269817/1000000)⟩⟩, ⟨.polynomial 40, [34, 28, 15, 18, 33, 3, 16], ⟨136, true, (2129/8000)⟩⟩, ⟨.polynomial 22, [39, 2, 9], ⟨46, true, (338071/1000000)⟩⟩, ⟨.polynomial 41, [12, 10, 31], ⟨146, true, (87377/250000)⟩⟩, ⟨.polynomial 24, [25, 22, 7], ⟨146, false, (444929/1000000)⟩⟩, ⟨.polynomial 25, [12, 23, 32], ⟨478, true, (2061/6250)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (2061/6250)⟩, ⟨146, false, (444929/1000000)⟩, ⟨146, true, (87377/250000)⟩, ⟨46, true, (338071/1000000)⟩, ⟨136, true, (2129/8000)⟩, ⟨36, true, (269817/1000000)⟩, ⟨67, true, (14851/125000)⟩, ⟨78, true, (3821/15625)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 31, [17, 1], ⟨149, true, (184063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [32, 39, 4, 6, 32], ⟨36, false, (408259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [33, 40, 5, 7, 18, 31], ⟨136, false, (103577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [34, 41, 6, 8, 45, 40], ⟨468, true, (28589/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [34, 4, 11, 47, 34], ⟨78, false, (330229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,1, false⟩, [35, 5, 12, 48, 19, 40], ⟨147, true, (136811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 1,8, true⟩, [36, 6, 13, 49, 31, 33], ⟨178, false, (140717/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,3, false⟩, [8, 41, 20, 1, 51, 23, 12], ⟨37, true, (4383/15625)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (4383/15625)⟩, ⟨178, false, (140717/500000)⟩, ⟨147, true, (136811/1000000)⟩, ⟨78, false, (330229/1000000)⟩, ⟨468, true, (28589/250000)⟩, ⟨136, false, (103577/250000)⟩, ⟨36, false, (408259/1000000)⟩, ⟨149, true, (184063/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,8, false⟩, [9, 42, 21, 2, 50, 33, 19], ⟨78, true, (26259/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 43, 22, 3, 48, 13], ⟨137, true, (226891/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [37, 18, 10, 4, 37], ⟨478, false, (406681/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 44, 7, 24, 55, 3, 23], ⟨36, true, (36537/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,7, false⟩, [1, 45, 8, 25, 55, 7], ⟨67, false, (140587/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [2, 46, 9, 26, 55, 4], ⟨68, true, (116271/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [3, 47, 10, 27, 53, 4, 24], ⟨136, true, (5629/20000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [4, 48, 11, 28, 50, 23], ⟨168, true, (217613/1000000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (217613/1000000)⟩, ⟨136, true, (5629/20000)⟩, ⟨68, true, (116271/500000)⟩, ⟨67, false, (140587/1000000)⟩, ⟨36, true, (36537/125000)⟩, ⟨478, false, (406681/1000000)⟩, ⟨137, true, (226891/1000000)⟩, ⟨78, true, (26259/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 42, [4, 19, 54], ⟨34, true, (723367/1000000)⟩⟩, ⟨.polynomial 0, [47, 60, 8], ⟨478, false, (397399/1000000)⟩⟩, ⟨.polynomial 43, [56, 3, 20], ⟨134, true, (361979/500000)⟩⟩, ⟨.polynomial 34, [13, 32, 53], ⟨146, true, (178037/500000)⟩⟩, ⟨.polynomial 1, [47, 0, 16], ⟨168, false, (282559/1000000)⟩⟩, ⟨.polynomial 35, [34, 17, 54], ⟨478, true, (333619/1000000)⟩⟩, ⟨.polynomial 35, [4, 18, 55], ⟨467, false, (190043/1000000)⟩⟩, ⟨.polynomial 37, [69, 37, 68, 6, 55], ⟨13, true, (113223/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (113223/1000000)⟩, ⟨467, false, (190043/1000000)⟩, ⟨478, true, (333619/1000000)⟩, ⟨168, false, (282559/1000000)⟩, ⟨146, true, (178037/500000)⟩, ⟨134, true, (361979/500000)⟩, ⟨478, false, (397399/1000000)⟩, ⟨34, true, (723367/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨13, true, (113223/1000000)⟩, ⟨467, false, (190043/1000000)⟩, ⟨478, true, (333619/1000000)⟩, ⟨168, false, (282559/1000000)⟩, ⟨146, true, (178037/500000)⟩, ⟨134, true, (361979/500000)⟩, ⟨478, false, (397399/1000000)⟩, ⟨168, true, (217613/1000000)⟩, ⟨68, true, (116271/500000)⟩, ⟨67, false, (140587/1000000)⟩, ⟨178, false, (140717/500000)⟩, ⟨136, false, (103577/250000)⟩, ⟨36, false, (408259/1000000)⟩, ⟨149, true, (184063/1000000)⟩, ⟨46, true, (338071/1000000)⟩, ⟨67, true, (14851/125000)⟩, ⟨18, true, (5571/50000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 17, 21, 22, 23, 27, 30, 49, 51, 52, 54, 57, 58, 60, 62, 64, 65, 66, 67] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 44, [0, 13, 24, 5, 18], ⟨14, true, (6389/50000)⟩⟩, ⟨.polynomial 45, [26, 8, 17, 22, 11], ⟨16, true, (108729/1000000)⟩⟩, ⟨.polynomial 46, [16, 24, 10, 25, 14], ⟨468, true, (129983/1000000)⟩⟩, ⟨.polynomial 47, [17, 23, 18, 0, 4], ⟨68, true, (2467/10000)⟩⟩, ⟨.polynomial 48, [2, 24, 0, 25, 13], ⟨168, true, (2939/12500)⟩⟩, ⟨.polynomial 49, [28, 0, 27, 9, 16], ⟨468, true, (26541/200000)⟩⟩, ⟨.polynomial 50, [10, 26, 0, 27, 9], ⟨467, true, (80437/500000)⟩⟩, ⟨.polynomial 51, [34, 28, 32, 0, 16], ⟨147, true, (8397/50000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (8397/50000)⟩, ⟨467, true, (80437/500000)⟩, ⟨468, true, (26541/200000)⟩, ⟨168, true, (2939/12500)⟩, ⟨68, true, (2467/10000)⟩, ⟨468, true, (129983/1000000)⟩, ⟨16, true, (108729/1000000)⟩, ⟨14, true, (6389/50000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [0, 28, 10, 29, 18], ⟨467, true, (8287/50000)⟩⟩, ⟨.polynomial 13, [1, 29, 11, 30, 10], ⟨178, true, (61361/250000)⟩⟩, ⟨.polynomial 14, [36, 0, 26, 12, 27], ⟨78, true, (137791/500000)⟩⟩, ⟨.polynomial 15, [37, 31, 0, 5, 17], ⟨68, true, (254437/1000000)⟩⟩, ⟨.polynomial 20, [11, 32, 28, 3, 38, 33, 29], ⟨67, true, (6301/50000)⟩⟩, ⟨.polynomial 22, [40, 0, 4], ⟨46, true, (9619/25000)⟩⟩, ⟨.polynomial 23, [33, 2, 8], ⟨46, false, (365847/1000000)⟩⟩]
def state13 : List Endpoint := [⟨46, false, (365847/1000000)⟩, ⟨46, true, (9619/25000)⟩, ⟨67, true, (6301/50000)⟩, ⟨68, true, (254437/1000000)⟩, ⟨78, true, (137791/500000)⟩, ⟨178, true, (61361/250000)⟩, ⟨467, true, (8287/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hAEP hAEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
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
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 1) (u := 0) (low := (9619/25000)) (high := (365847/1000000))
    hstate13 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmmmm
