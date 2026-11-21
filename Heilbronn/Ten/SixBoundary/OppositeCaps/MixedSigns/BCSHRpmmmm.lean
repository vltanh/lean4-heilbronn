module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/SH route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmmm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,2,8) true, Bracket.fact (8,0,7) false, Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (7,3,5) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,0) true) :: (Bracket.fact (7,3,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .central false, false, true⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb16 := (Bracket.fact (2,9,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hc := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : 0 < Bracket.eval W (8,0,7) := lt_of_le_of_ne hn hc.symm
    exact p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 0
      ⟨Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,3,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (8,0,6)) (sg := true) ht16 (by decide)⟩ ⟨Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,3,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide), hp⟩
  let tb17 := (Bracket.fact (8,0,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,2,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,2,3,8⟩) ht17
      (by decide : Plucker.infer ⟨7,0,2,3,8⟩ tb17 = some (Bracket.fact (7,2,8) true))
  let tb18 := (Bracket.fact (7,2,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨169, false, (514555822101/759275000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((514555822101/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(1,[26, 369]), (-1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 3 4 1 6 7 9
def clause : Clause := [[(-1,[167, 349]), (-1,[679, 134]), (-1,[179, 346]), (1,[169, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.quad (0,2,3,4) [6, 7] false
def clause : Clause := [(rel.index facts true).getD []]
end C6

namespace C7
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C7

namespace C8
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C8

namespace C9
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := earSupportTerms (4,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def terms : SignedPoly := earSupportTerms (2,0,1,9,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨0,4,5,6,9⟩
def clause : Clause := [[(-1,[45, 69]), (-1,[46, 59]), (1,[49, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(-1,[367, 49]), (-1,[679, 34]), (1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(1,[23, 369]), (-1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 0 2 3 9
def clause : Clause := [[(-1,[23, 179]), (-1,[239, 17]), (1,[39, 127]), (-1,[29, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,2,3,4) [6, 7] false (by decide +kernel),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C8.terms (by simpa [C8.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C9.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C9.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C10.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C10.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 0 1 9 3 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 56, 43], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [62, 53, 61, 58, 14], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [63, 34, 59, 43, 11], ⟨235, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [59, 41, 49, 46, 2], ⟨369, true, (69917/500000)⟩⟩, ⟨.polynomial 4, [24, 38, 21, 41, 22, 40, 4], ⟨347, true, (94727/1000000)⟩⟩, ⟨.polynomial 5, [42, 22, 28, 33, 39, 25, 6], ⟨467, true, (46519/500000)⟩⟩, ⟨.polynomial 6, [21], ⟨34, true, (310593/1000000)⟩⟩, ⟨.polynomial 7, [49, 22], ⟨37, true, (80399/500000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (80399/500000)⟩, ⟨34, true, (310593/1000000)⟩, ⟨467, true, (46519/500000)⟩, ⟨347, true, (94727/1000000)⟩, ⟨369, true, (69917/500000)⟩, ⟨235, true, (22731/200000)⟩, ⟨13, true, (11851/125000)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 9, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 10, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,4, false⟩, [26, 54, 67, 70, 25, 22], ⟨46, false, (39199/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, false⟩, [27, 55, 68, 71, 25, 22], ⟨56, false, (648399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, false⟩, [28, 56, 69, 72, 25, 21], ⟨69, false, (602633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [29, 57, 70, 73, 72, 17], ⟨269, false, (409881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [30, 58, 71, 74, 8, 6], ⟨346, true, (63257/500000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (63257/500000)⟩, ⟨269, false, (409881/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [31, 59, 72, 75, 73, 13], ⟨356, true, (115459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [32, 60, 73, 76, 70, 57, 52], ⟨468, true, (132911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, false⟩, [33, 61, 74, 77, 7, 20, 19], ⟨169, false, (570819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [30, 14, 73, 11, 34, 24], ⟨237, false, (561289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [8, 14, 67, 74, 68, 43, 39], ⟨179, true, (6029/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [7, 38, 65, 68, 74, 3, 43], ⟨478, true, (127863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,6, true⟩, [28, 38, 66, 67, 78, 49, 18], ⟨367, true, (97969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 0, 62, 66, 83, 21, 72], ⟨16, true, (93299/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (93299/1000000)⟩, ⟨367, true, (97969/1000000)⟩, ⟨478, true, (127863/1000000)⟩, ⟨179, true, (6029/50000)⟩, ⟨237, false, (561289/1000000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨468, true, (132911/1000000)⟩, ⟨356, true, (115459/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [25, 3, 50, 53, 80, 0, 70], ⟨67, true, (118109/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [6, 42, 4, 45, 62, 9, 59], ⟨347, true, (182601/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [7, 43, 5, 46, 59, 9, 57], ⟨357, true, (7587/50000)⟩⟩, ⟨.polynomial 11, [80, 41], ⟨248, true, (4057/31250)⟩⟩, ⟨.polynomial 12, [89, 31], ⟨29, true, (116207/1000000)⟩⟩, ⟨.polynomial 13, [21, 83, 3], ⟨34, true, (436399/1000000)⟩⟩, ⟨.polynomial 14, [22, 74, 56], ⟨39, true, (173399/500000)⟩⟩, ⟨.polynomial 15, [85, 6, 25], ⟨46, true, (304147/1000000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (304147/1000000)⟩, ⟨39, true, (173399/500000)⟩, ⟨34, true, (436399/1000000)⟩, ⟨29, true, (116207/1000000)⟩, ⟨248, true, (4057/31250)⟩, ⟨357, true, (7587/50000)⟩, ⟨347, true, (182601/1000000)⟩, ⟨67, true, (118109/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨46, true, (304147/1000000)⟩, ⟨39, true, (173399/500000)⟩, ⟨34, true, (436399/1000000)⟩, ⟨29, true, (116207/1000000)⟩, ⟨248, true, (4057/31250)⟩, ⟨357, true, (7587/50000)⟩, ⟨347, true, (182601/1000000)⟩, ⟨67, true, (118109/1000000)⟩, ⟨367, true, (97969/1000000)⟩, ⟨478, true, (127863/1000000)⟩, ⟨179, true, (6029/50000)⟩, ⟨269, false, (409881/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨459, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 17, 18, 19, 20, 22, 23, 31, 33, 35, 36, 37, 39, 40, 42, 43, 44, 46, 47, 49, 52, 53, 54, 55, 56, 57, 59, 61, 62, 66, 67, 69, 70, 71, 73, 75, 76, 77, 80, 81, 82, 83, 86, 87, 88, 91, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 16, [52, 47, 9], ⟨48, true, (313863/1000000)⟩⟩, ⟨.polynomial 17, [8, 47, 30], ⟨69, true, (304109/1000000)⟩⟩, ⟨.polynomial 18, [47, 45, 10], ⟨237, true, (283969/1000000)⟩⟩, ⟨.polynomial 19, [33, 13, 32], ⟨169, true, (15329/50000)⟩⟩, ⟨.polynomial 20, [61, 52, 60, 5, 30], ⟨13, true, (101113/1000000)⟩⟩, ⟨.polynomial 21, [58, 3, 5, 55, 18], ⟨49, true, (5949/50000)⟩⟩, ⟨.polynomial 22, [8, 51, 60, 22, 34], ⟨346, true, (153509/1000000)⟩⟩, ⟨.polynomial 3, [61, 49, 5, 52, 24], ⟨369, true, (18659/125000)⟩⟩]
def state4 : List Endpoint := [⟨369, true, (18659/125000)⟩, ⟨346, true, (153509/1000000)⟩, ⟨49, true, (5949/50000)⟩, ⟨13, true, (101113/1000000)⟩, ⟨169, true, (15329/50000)⟩, ⟨237, true, (283969/1000000)⟩, ⟨69, true, (304109/1000000)⟩, ⟨48, true, (313863/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [16, 2, 37, 10, 0, 60, 22], ⟨379, true, (105429/1000000)⟩⟩, ⟨.polynomial 5, [50, 38, 42, 17, 48, 39, 27], ⟨467, true, (93707/1000000)⟩⟩, ⟨.polynomial 24, [55, 52, 2], ⟨239, true, (41909/125000)⟩⟩, ⟨.polynomial 7, [8, 39], ⟨37, true, (81831/500000)⟩⟩, ⟨.polynomial 25, [8, 23], ⟨129, true, (183743/1000000)⟩⟩, ⟨.polynomial 26, [66, 28], ⟨49, true, (60781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [42, 59, 68, 69, 17, 33], ⟨269, false, (202451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [43, 60, 69, 70, 14, 19, 55], ⟨468, true, (74147/500000)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (74147/500000)⟩, ⟨269, false, (202451/500000)⟩, ⟨49, true, (60781/500000)⟩, ⟨129, true, (183743/1000000)⟩, ⟨37, true, (81831/500000)⟩, ⟨239, true, (41909/125000)⟩, ⟨467, true, (93707/1000000)⟩, ⟨379, true, (105429/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [41, 22, 68, 4, 44, 37], ⟨237, false, (537567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [41, 22, 68, 5, 16, 57, 52], ⟨478, true, (32809/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [32, 8, 25, 70, 66, 51, 14], ⟨179, true, (12467/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [41, 1, 66, 71, 73, 12, 55], ⟨367, true, (100473/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [32, 49, 66, 27, 22, 13, 59], ⟨347, true, (100479/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [33, 50, 67, 28, 20, 5, 53], ⟨478, true, (135617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 2, 65, 67, 78, 17, 71], ⟨16, true, (94403/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [41, 4, 14, 60, 77, 0, 21], ⟨67, true, (30417/250000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (30417/250000)⟩, ⟨16, true, (94403/1000000)⟩, ⟨478, true, (135617/1000000)⟩, ⟨347, true, (100479/500000)⟩, ⟨367, true, (100473/1000000)⟩, ⟨179, true, (12467/100000)⟩, ⟨478, true, (32809/250000)⟩, ⟨237, false, (537567/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 11, [23, 51], ⟨248, true, (146047/1000000)⟩⟩, ⟨.polynomial 13, [13, 77, 4], ⟨34, true, (22881/50000)⟩⟩, ⟨.polynomial 14, [14, 72, 17], ⟨39, true, (362091/1000000)⟩⟩, ⟨.polynomial 16, [79, 74, 5], ⟨48, true, (321617/1000000)⟩⟩, ⟨.polynomial 17, [4, 74, 57], ⟨69, true, (76917/250000)⟩⟩, ⟨.polynomial 18, [74, 72, 9], ⟨237, true, (286473/1000000)⟩⟩, ⟨.polynomial 19, [60, 11, 59], ⟨169, true, (31067/100000)⟩⟩, ⟨.polynomial 20, [88, 79, 87, 4, 57], ⟨13, true, (3237/31250)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (3237/31250)⟩, ⟨169, true, (31067/100000)⟩, ⟨237, true, (286473/1000000)⟩, ⟨69, true, (76917/250000)⟩, ⟨48, true, (321617/1000000)⟩, ⟨39, true, (362091/1000000)⟩, ⟨34, true, (22881/50000)⟩, ⟨248, true, (146047/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨13, true, (3237/31250)⟩, ⟨169, true, (31067/100000)⟩, ⟨237, true, (286473/1000000)⟩, ⟨69, true, (76917/250000)⟩, ⟨48, true, (321617/1000000)⟩, ⟨34, true, (22881/50000)⟩, ⟨248, true, (146047/1000000)⟩, ⟨67, true, (30417/250000)⟩, ⟨478, true, (135617/1000000)⟩, ⟨347, true, (100479/500000)⟩, ⟨367, true, (100473/1000000)⟩, ⟨269, false, (202451/500000)⟩, ⟨49, true, (60781/500000)⟩, ⟨129, true, (183743/1000000)⟩, ⟨37, true, (81831/500000)⟩, ⟨239, true, (41909/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 17, 18, 19, 20, 21, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 27, [55, 13, 54, 15, 22], ⟨29, true, (62459/500000)⟩⟩, ⟨.polynomial 22, [6, 46, 53, 19, 30], ⟨346, true, (158063/1000000)⟩⟩, ⟨.polynomial 3, [54, 44, 5, 47, 21], ⟨369, true, (15061/100000)⟩⟩, ⟨.polynomial 23, [13, 15, 33, 8, 0, 54, 20], ⟨379, true, (109663/1000000)⟩⟩, ⟨.polynomial 5, [45, 34, 38, 14, 43, 35, 24], ⟨467, true, (18809/200000)⟩⟩, ⟨.polynomial 28, [19, 51, 1], ⟨39, true, (14653/40000)⟩⟩, ⟨.polynomial 24, [51, 48, 3], ⟨239, true, (33661/100000)⟩⟩, ⟨.polynomial 7, [9, 36], ⟨37, true, (33021/200000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (33021/200000)⟩, ⟨239, true, (33661/100000)⟩, ⟨39, true, (14653/40000)⟩, ⟨467, true, (18809/200000)⟩, ⟨379, true, (109663/1000000)⟩, ⟨369, true, (15061/100000)⟩, ⟨346, true, (158063/1000000)⟩, ⟨29, true, (62459/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [9, 19], ⟨129, true, (187707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [38, 54, 61, 62, 8, 30], ⟨269, false, (50379/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [39, 55, 62, 63, 4, 3], ⟨369, true, (30167/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [40, 56, 63, 64, 15, 17, 51], ⟨468, true, (153439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [38, 21, 63, 4, 41, 35], ⟨237, false, (532611/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [30, 8, 20, 64, 61, 47, 14], ⟨179, true, (31319/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [38, 22, 61, 65, 66, 12, 50], ⟨367, true, (20207/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [31, 45, 61, 22, 20, 13, 54], ⟨347, true, (207279/1000000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (207279/1000000)⟩, ⟨367, true, (20207/200000)⟩, ⟨179, true, (31319/250000)⟩, ⟨237, false, (532611/1000000)⟩, ⟨468, true, (153439/1000000)⟩, ⟨369, true, (30167/200000)⟩, ⟨269, false, (50379/125000)⟩, ⟨129, true, (187707/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [32, 46, 62, 23, 20, 4, 49], ⟨478, true, (137607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 60, 62, 71, 17, 66], ⟨16, true, (1482/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [38, 4, 14, 55, 70, 0, 21], ⟨67, true, (122227/1000000)⟩⟩, ⟨.polynomial 11, [23, 47], ⟨248, true, (29931/200000)⟩⟩, ⟨.polynomial 13, [12, 71, 4], ⟨34, true, (58173/125000)⟩⟩, ⟨.polynomial 14, [13, 67, 17], ⟨39, true, (45971/125000)⟩⟩, ⟨.polynomial 16, [73, 69, 5], ⟨48, true, (323607/1000000)⟩⟩, ⟨.polynomial 17, [4, 69, 53], ⟨69, true, (308227/1000000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (308227/1000000)⟩, ⟨48, true, (323607/1000000)⟩, ⟨39, true, (45971/125000)⟩, ⟨34, true, (58173/125000)⟩, ⟨248, true, (29931/200000)⟩, ⟨67, true, (122227/1000000)⟩, ⟨16, true, (1482/15625)⟩, ⟨478, true, (137607/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [69, 67, 9], ⟨237, true, (57407/200000)⟩⟩, ⟨.polynomial 29, [70, 67, 14], ⟨239, true, (67367/200000)⟩⟩, ⟨.polynomial 19, [57, 12, 56], ⟨169, true, (77819/250000)⟩⟩, ⟨.polynomial 20, [82, 75, 81, 5, 54], ⟨13, true, (104501/1000000)⟩⟩, ⟨.polynomial 27, [83, 19, 82, 2, 50], ⟨29, true, (126813/1000000)⟩⟩, ⟨.polynomial 22, [8, 74, 81, 47, 58], ⟨346, true, (159729/1000000)⟩⟩, ⟨.polynomial 30, [82, 4, 8, 75, 59], ⟨369, true, (151193/1000000)⟩⟩, ⟨.polynomial 23, [16, 43, 61, 10, 0, 82, 48], ⟨379, true, (111009/1000000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (111009/1000000)⟩, ⟨369, true, (151193/1000000)⟩, ⟨346, true, (159729/1000000)⟩, ⟨29, true, (126813/1000000)⟩, ⟨13, true, (104501/1000000)⟩, ⟨169, true, (77819/250000)⟩, ⟨239, true, (67367/200000)⟩, ⟨237, true, (57407/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [87, 18, 6, 81, 3, 69, 57], ⟨127, true, (11627/125000)⟩⟩, ⟨.polynomial 5, [74, 63, 67, 18, 72, 64, 53], ⟨467, true, (94121/1000000)⟩⟩, ⟨.polynomial 28, [26, 80, 2], ⟨39, true, (184557/500000)⟩⟩, ⟨.polynomial 24, [80, 77, 4], ⟨239, true, (337193/1000000)⟩⟩, ⟨.polynomial 7, [11, 65], ⟨37, true, (165429/1000000)⟩⟩, ⟨.polynomial 25, [10, 27], ⟨129, true, (94321/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [67, 83, 90, 91, 9, 59], ⟨269, false, (201313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [68, 84, 91, 92, 4, 3], ⟨369, true, (75779/500000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (75779/500000)⟩, ⟨269, false, (201313/500000)⟩, ⟨129, true, (94321/500000)⟩, ⟨37, true, (165429/1000000)⟩, ⟨239, true, (337193/1000000)⟩, ⟨39, true, (184557/500000)⟩, ⟨467, true, (94121/1000000)⟩, ⟨127, true, (11627/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨369, true, (75779/500000)⟩, ⟨269, false, (201313/500000)⟩, ⟨129, true, (94321/500000)⟩, ⟨37, true, (165429/1000000)⟩, ⟨467, true, (94121/1000000)⟩, ⟨127, true, (11627/125000)⟩, ⟨379, true, (111009/1000000)⟩, ⟨346, true, (159729/1000000)⟩, ⟨13, true, (104501/1000000)⟩, ⟨169, true, (77819/250000)⟩, ⟨69, true, (308227/1000000)⟩, ⟨48, true, (323607/1000000)⟩, ⟨34, true, (58173/125000)⟩, ⟨248, true, (29931/200000)⟩, ⟨67, true, (122227/1000000)⟩, ⟨478, true, (137607/1000000)⟩, ⟨347, true, (207279/1000000)⟩, ⟨49, true, (60781/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 6, 7, 8, 10, 12, 13, 16, 17, 19, 20, 21, 23, 24, 52, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [30, 45, 52, 53, 11, 13, 40], ⟨468, true, (1933/12500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [31, 46, 53, 54, 50, 6, 38], ⟨167, true, (93003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [29, 18, 53, 5, 32, 26], ⟨237, false, (106181/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [22, 7, 17, 54, 51, 37, 12], ⟨179, true, (62683/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [29, 19, 51, 55, 56, 11, 40], ⟨367, true, (101241/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [23, 36, 51, 19, 17, 12, 44], ⟨347, true, (104781/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [24, 37, 52, 20, 17, 5, 39], ⟨478, true, (1381/10000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 50, 52, 61, 15, 56], ⟨16, true, (47507/500000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (47507/500000)⟩, ⟨478, true, (1381/10000)⟩, ⟨347, true, (104781/500000)⟩, ⟨367, true, (101241/1000000)⟩, ⟨179, true, (62683/500000)⟩, ⟨237, false, (106181/200000)⟩, ⟨167, true, (93003/1000000)⟩, ⟨468, true, (1933/12500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [29, 4, 14, 45, 60, 0, 18], ⟨67, true, (30583/250000)⟩⟩, ⟨.polynomial 11, [20, 38], ⟨248, true, (150581/1000000)⟩⟩, ⟨.polynomial 13, [13, 61, 4], ⟨34, true, (467991/1000000)⟩⟩, ⟨.polynomial 14, [14, 57, 17], ⟨39, true, (184719/500000)⟩⟩, ⟨.polynomial 16, [63, 59, 5], ⟨48, true, (3241/10000)⟩⟩, ⟨.polynomial 17, [4, 59, 44], ⟨69, true, (77083/250000)⟩⟩, ⟨.polynomial 18, [59, 57, 9], ⟨237, true, (287241/1000000)⟩⟩, ⟨.polynomial 29, [60, 57, 15], ⟨239, true, (168779/500000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (168779/500000)⟩, ⟨237, true, (287241/1000000)⟩, ⟨69, true, (77083/250000)⟩, ⟨48, true, (3241/10000)⟩, ⟨39, true, (184719/500000)⟩, ⟨34, true, (467991/1000000)⟩, ⟨248, true, (150581/1000000)⟩, ⟨67, true, (30583/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [14, 12, 47], ⟨169, true, (311369/1000000)⟩⟩, ⟨.polynomial 20, [72, 65, 71, 5, 45], ⟨13, true, (104771/1000000)⟩⟩, ⟨.polynomial 27, [73, 20, 72, 2, 41], ⟨29, true, (127311/1000000)⟩⟩, ⟨.polynomial 22, [8, 64, 71, 39, 49], ⟨346, true, (5009/31250)⟩⟩, ⟨.polynomial 30, [72, 4, 8, 65, 50], ⟨369, true, (75853/500000)⟩⟩, ⟨.polynomial 23, [16, 38, 52, 10, 0, 72, 40], ⟨379, true, (13939/125000)⟩⟩, ⟨.polynomial 31, [77, 18, 6, 71, 3, 59, 48], ⟨127, true, (93181/1000000)⟩⟩, ⟨.polynomial 5, [64, 54, 57, 18, 62, 21, 44], ⟨467, true, (94149/1000000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (94149/1000000)⟩, ⟨127, true, (93181/1000000)⟩, ⟨379, true, (13939/125000)⟩, ⟨369, true, (75853/500000)⟩, ⟨346, true, (5009/31250)⟩, ⟨29, true, (127311/1000000)⟩, ⟨13, true, (104771/1000000)⟩, ⟨169, true, (311369/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [27, 70, 2], ⟨39, true, (369941/1000000)⟩⟩, ⟨.polynomial 24, [70, 67, 4], ⟨239, true, (168853/500000)⟩⟩, ⟨.polynomial 7, [11, 56], ⟨37, true, (165547/1000000)⟩⟩, ⟨.polynomial 25, [10, 28], ⟨129, true, (94411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [58, 73, 80, 81, 9, 50], ⟨269, false, (402519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [59, 74, 81, 82, 4, 3], ⟨369, true, (75923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [60, 75, 82, 83, 17, 20, 70], ⟨468, true, (2421/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [61, 76, 83, 84, 80, 8, 68], ⟨167, true, (46519/500000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (46519/500000)⟩, ⟨468, true, (2421/15625)⟩, ⟨369, true, (75923/500000)⟩, ⟨269, false, (402519/1000000)⟩, ⟨129, true, (94411/500000)⟩, ⟨37, true, (165547/1000000)⟩, ⟨239, true, (168853/500000)⟩, ⟨39, true, (369941/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨167, true, (46519/500000)⟩, ⟨468, true, (2421/15625)⟩, ⟨369, true, (75923/500000)⟩, ⟨269, false, (402519/1000000)⟩, ⟨129, true, (94411/500000)⟩, ⟨37, true, (165547/1000000)⟩, ⟨467, true, (94149/1000000)⟩, ⟨379, true, (13939/125000)⟩, ⟨346, true, (5009/31250)⟩, ⟨13, true, (104771/1000000)⟩, ⟨169, true, (311369/1000000)⟩, ⟨69, true, (77083/250000)⟩, ⟨48, true, (3241/10000)⟩, ⟨34, true, (467991/1000000)⟩, ⟨67, true, (30583/250000)⟩, ⟨478, true, (1381/10000)⟩, ⟨347, true, (104781/500000)⟩, ⟨49, true, (60781/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 8, 10, 12, 14, 15, 18, 19, 21, 23, 25, 26, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [27, 16, 51, 5, 30, 24], ⟨237, false, (530289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [20, 7, 15, 52, 49, 35, 11], ⟨179, true, (6269/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [27, 17, 49, 53, 54, 10, 38], ⟨367, true, (10131/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [21, 34, 49, 17, 16, 11, 42], ⟨347, true, (105163/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [22, 35, 50, 18, 16, 5, 37], ⟨478, true, (138223/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 48, 50, 59, 14, 54], ⟨16, true, (11883/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [27, 4, 13, 43, 58, 0, 17], ⟨67, true, (30589/250000)⟩⟩, ⟨.polynomial 11, [19, 36], ⟨248, true, (15081/100000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (15081/100000)⟩, ⟨67, true, (30589/250000)⟩, ⟨16, true, (11883/125000)⟩, ⟨478, true, (138223/1000000)⟩, ⟨347, true, (105163/500000)⟩, ⟨367, true, (10131/100000)⟩, ⟨179, true, (6269/50000)⟩, ⟨237, false, (530289/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [13, 59, 4], ⟨34, true, (468873/1000000)⟩⟩, ⟨.polynomial 14, [14, 55, 16], ⟨39, true, (370059/1000000)⟩⟩, ⟨.polynomial 16, [61, 57, 5], ⟨48, true, (324223/1000000)⟩⟩, ⟨.polynomial 17, [4, 57, 42], ⟨69, true, (77089/250000)⟩⟩, ⟨.polynomial 18, [57, 55, 9], ⟨237, true, (28731/100000)⟩⟩, ⟨.polynomial 29, [58, 55, 15], ⟨239, true, (168923/500000)⟩⟩, ⟨.polynomial 19, [14, 12, 45], ⟨169, true, (155709/500000)⟩⟩, ⟨.polynomial 20, [70, 63, 69, 5, 43], ⟨13, true, (13109/125000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (13109/125000)⟩, ⟨169, true, (155709/500000)⟩, ⟨239, true, (168923/500000)⟩, ⟨237, true, (28731/100000)⟩, ⟨69, true, (77089/250000)⟩, ⟨48, true, (324223/1000000)⟩, ⟨39, true, (370059/1000000)⟩, ⟨34, true, (468873/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [71, 20, 70, 2, 39], ⟨29, true, (127427/1000000)⟩⟩, ⟨.polynomial 22, [8, 62, 69, 37, 47], ⟨346, true, (80239/500000)⟩⟩, ⟨.polynomial 30, [70, 4, 8, 63, 48], ⟨369, true, (151901/1000000)⟩⟩, ⟨.polynomial 23, [16, 36, 50, 10, 0, 70, 38], ⟨379, true, (22337/200000)⟩⟩, ⟨.polynomial 31, [75, 18, 6, 69, 3, 57, 46], ⟨127, true, (9323/100000)⟩⟩, ⟨.polynomial 5, [62, 52, 55, 18, 60, 21, 42], ⟨467, true, (94167/1000000)⟩⟩, ⟨.polynomial 28, [27, 68, 2], ⟨39, true, (46279/125000)⟩⟩, ⟨.polynomial 24, [68, 65, 4], ⟨239, true, (337901/1000000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (337901/1000000)⟩, ⟨39, true, (46279/125000)⟩, ⟨467, true, (94167/1000000)⟩, ⟨127, true, (9323/100000)⟩, ⟨379, true, (22337/200000)⟩, ⟨369, true, (151901/1000000)⟩, ⟨346, true, (80239/500000)⟩, ⟨29, true, (127427/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [11, 54], ⟨37, true, (165587/1000000)⟩⟩, ⟨.polynomial 25, [10, 28], ⟨129, true, (47221/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [56, 71, 78, 79, 3, 2], ⟨369, true, (3039/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [57, 72, 79, 80, 16, 19, 67], ⟨468, true, (7751/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [58, 73, 80, 81, 77, 7, 65], ⟨167, true, (93049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [56, 25, 80, 4, 59, 53], ⟨237, false, (265041/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [49, 8, 23, 81, 78, 64, 15], ⟨179, true, (125387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [56, 26, 78, 82, 83, 13, 67], ⟨367, true, (50667/500000)⟩⟩]
def state20 : List Endpoint := [⟨367, true, (50667/500000)⟩, ⟨179, true, (125387/1000000)⟩, ⟨237, false, (265041/500000)⟩, ⟨167, true, (93049/1000000)⟩, ⟨468, true, (7751/50000)⟩, ⟨369, true, (3039/20000)⟩, ⟨129, true, (47221/250000)⟩, ⟨37, true, (165587/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨367, true, (50667/500000)⟩, ⟨179, true, (125387/1000000)⟩, ⟨237, false, (265041/500000)⟩, ⟨167, true, (93049/1000000)⟩, ⟨468, true, (7751/50000)⟩, ⟨369, true, (3039/20000)⟩, ⟨129, true, (47221/250000)⟩, ⟨37, true, (165587/1000000)⟩, ⟨379, true, (22337/200000)⟩, ⟨346, true, (80239/500000)⟩, ⟨13, true, (13109/125000)⟩, ⟨69, true, (77089/250000)⟩, ⟨48, true, (324223/1000000)⟩, ⟨34, true, (468873/1000000)⟩, ⟨67, true, (30589/250000)⟩, ⟨49, true, (60781/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 20, 21, 23, 25, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [16, 29, 44, 14, 13, 9, 37], ⟨347, true, (42117/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [17, 30, 45, 15, 13, 5, 32], ⟨478, true, (69127/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 43, 45, 54, 12, 49], ⟨16, true, (47541/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [22, 4, 11, 38, 53, 0, 14], ⟨67, true, (122363/1000000)⟩⟩, ⟨.polynomial 11, [16, 31], ⟨248, true, (37717/250000)⟩⟩, ⟨.polynomial 13, [12, 54, 4], ⟨34, true, (117293/250000)⟩⟩, ⟨.polynomial 14, [13, 50, 14], ⟨39, true, (11571/31250)⟩⟩, ⟨.polynomial 16, [56, 52, 5], ⟨48, true, (162127/500000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (162127/500000)⟩, ⟨39, true, (11571/31250)⟩, ⟨34, true, (117293/250000)⟩, ⟨248, true, (37717/250000)⟩, ⟨67, true, (122363/1000000)⟩, ⟨16, true, (47541/500000)⟩, ⟨478, true, (69127/500000)⟩, ⟨347, true, (42117/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [4, 52, 37], ⟨69, true, (308363/1000000)⟩⟩, ⟨.polynomial 18, [52, 50, 9], ⟨237, true, (143667/500000)⟩⟩, ⟨.polynomial 29, [53, 50, 15], ⟨239, true, (6759/20000)⟩⟩, ⟨.polynomial 19, [14, 12, 40], ⟨169, true, (77859/250000)⟩⟩, ⟨.polynomial 20, [65, 58, 64, 5, 38], ⟨13, true, (52453/500000)⟩⟩, ⟨.polynomial 27, [66, 19, 65, 2, 34], ⟨29, true, (31867/250000)⟩⟩, ⟨.polynomial 22, [8, 57, 64, 32, 42], ⟨346, true, (80271/500000)⟩⟩, ⟨.polynomial 30, [65, 4, 8, 58, 43], ⟨369, true, (151969/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (151969/1000000)⟩, ⟨346, true, (80271/500000)⟩, ⟨29, true, (31867/250000)⟩, ⟨13, true, (52453/500000)⟩, ⟨169, true, (77859/250000)⟩, ⟨239, true, (6759/20000)⟩, ⟨237, true, (143667/500000)⟩, ⟨69, true, (308363/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 23, [16, 31, 45, 10, 0, 65, 33], ⟨379, true, (1746/15625)⟩⟩, ⟨.polynomial 31, [70, 18, 6, 64, 3, 52, 41], ⟨127, true, (93249/1000000)⟩⟩, ⟨.polynomial 5, [57, 47, 50, 18, 55, 21, 37], ⟨467, true, (94173/1000000)⟩⟩, ⟨.polynomial 28, [26, 63, 2], ⟨39, true, (370331/1000000)⟩⟩, ⟨.polynomial 24, [63, 60, 4], ⟨239, true, (337969/1000000)⟩⟩, ⟨.polynomial 7, [11, 49], ⟨37, true, (165601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [50, 65, 72, 73, 8, 42], ⟨269, false, (80497/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [51, 66, 73, 74, 3, 2], ⟨369, true, (75993/500000)⟩⟩]
def state23 : List Endpoint := [⟨369, true, (75993/500000)⟩, ⟨269, false, (80497/200000)⟩, ⟨37, true, (165601/1000000)⟩, ⟨239, true, (337969/1000000)⟩, ⟨39, true, (370331/1000000)⟩, ⟨467, true, (94173/1000000)⟩, ⟨127, true, (93249/1000000)⟩, ⟨379, true, (1746/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [52, 67, 74, 75, 16, 19, 62], ⟨468, true, (155039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [53, 68, 75, 76, 72, 7, 60], ⟨167, true, (93053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [51, 25, 75, 4, 54, 48], ⟨237, false, (132503/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [44, 8, 23, 76, 73, 59, 15], ⟨179, true, (12539/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [51, 26, 73, 77, 78, 13, 62], ⟨367, true, (101341/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [45, 58, 73, 25, 23, 14, 66], ⟨347, true, (13167/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [46, 59, 74, 26, 22, 5, 61], ⟨478, true, (138261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 72, 74, 83, 18, 78], ⟨16, true, (95089/1000000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (95089/1000000)⟩, ⟨478, true, (138261/1000000)⟩, ⟨347, true, (13167/62500)⟩, ⟨367, true, (101341/1000000)⟩, ⟨179, true, (12539/100000)⟩, ⟨237, false, (132503/250000)⟩, ⟨167, true, (93053/1000000)⟩, ⟨468, true, (155039/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨16, true, (95089/1000000)⟩, ⟨478, true, (138261/1000000)⟩, ⟨347, true, (13167/62500)⟩, ⟨367, true, (101341/1000000)⟩, ⟨179, true, (12539/100000)⟩, ⟨167, true, (93053/1000000)⟩, ⟨369, true, (75993/500000)⟩, ⟨269, false, (80497/200000)⟩, ⟨37, true, (165601/1000000)⟩, ⟨379, true, (1746/15625)⟩, ⟨69, true, (308363/1000000)⟩, ⟨48, true, (162127/500000)⟩, ⟨49, true, (60781/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 6, 8, 9, 10, 15, 23, 24, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [16, 4, 9, 31, 46, 0, 10], ⟨67, true, (24473/200000)⟩⟩, ⟨.polynomial 11, [12, 24], ⟨248, true, (75441/500000)⟩⟩, ⟨.polynomial 13, [10, 47, 4], ⟨34, true, (469273/1000000)⟩⟩, ⟨.polynomial 14, [11, 43, 12], ⟨39, true, (74069/200000)⟩⟩, ⟨.polynomial 16, [49, 45, 5], ⟨48, true, (324261/1000000)⟩⟩, ⟨.polynomial 17, [4, 45, 30], ⟨69, true, (61673/200000)⟩⟩, ⟨.polynomial 18, [45, 43, 9], ⟨237, true, (287341/1000000)⟩⟩, ⟨.polynomial 29, [46, 43, 13], ⟨239, true, (168993/500000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (168993/500000)⟩, ⟨237, true, (287341/1000000)⟩, ⟨69, true, (61673/200000)⟩, ⟨48, true, (324261/1000000)⟩, ⟨39, true, (74069/200000)⟩, ⟨34, true, (469273/1000000)⟩, ⟨248, true, (75441/500000)⟩, ⟨67, true, (24473/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 19, [13, 12, 33], ⟨169, true, (311443/1000000)⟩⟩, ⟨.polynomial 20, [58, 51, 57, 5, 31], ⟨13, true, (52459/500000)⟩⟩, ⟨.polynomial 22, [7, 49, 56, 25, 34], ⟨346, true, (160563/1000000)⟩⟩, ⟨.polynomial 30, [57, 3, 7, 50, 35], ⟨369, true, (151993/1000000)⟩⟩, ⟨.polynomial 23, [15, 24, 37, 9, 0, 57, 26], ⟨379, true, (27941/250000)⟩⟩, ⟨.polynomial 5, [48, 38, 41, 16, 46, 18, 29], ⟨467, true, (3767/40000)⟩⟩, ⟨.polynomial 28, [22, 54, 1], ⟨39, true, (74073/200000)⟩⟩, ⟨.polynomial 24, [54, 51, 3], ⟨239, true, (337993/1000000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (337993/1000000)⟩, ⟨39, true, (74073/200000)⟩, ⟨467, true, (3767/40000)⟩, ⟨379, true, (27941/250000)⟩, ⟨369, true, (151993/1000000)⟩, ⟨346, true, (160563/1000000)⟩, ⟨13, true, (52459/500000)⟩, ⟨169, true, (311443/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 7, [9, 40], ⟨37, true, (33121/200000)⟩⟩, ⟨.polynomial 25, [8, 24], ⟨129, true, (18891/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [42, 57, 64, 65, 3, 2], ⟨369, true, (75999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [43, 58, 65, 66, 14, 17, 53], ⟨468, true, (38761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [41, 22, 65, 3, 44, 38], ⟨237, false, (529989/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 1,9, true⟩, [35, 7, 20, 66, 63, 49, 12], ⟨179, true, (125391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [41, 23, 63, 67, 68, 11, 52], ⟨367, true, (3167/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [36, 48, 63, 22, 20, 12, 56], ⟨347, true, (210701/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (210701/1000000)⟩, ⟨367, true, (3167/31250)⟩, ⟨179, true, (125391/1000000)⟩, ⟨237, false, (529989/1000000)⟩, ⟨468, true, (38761/250000)⟩, ⟨369, true, (75999/500000)⟩, ⟨129, true, (18891/100000)⟩, ⟨37, true, (33121/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [37, 49, 64, 23, 19, 4, 51], ⟨478, true, (138263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 62, 64, 73, 15, 68], ⟨16, true, (95091/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,6, false⟩, [42, 4, 13, 57, 72, 0, 20], ⟨67, true, (61183/500000)⟩⟩, ⟨.polynomial 11, [22, 50], ⟨248, true, (30177/200000)⟩⟩, ⟨.polynomial 13, [11, 73, 4], ⟨34, true, (234653/500000)⟩⟩, ⟨.polynomial 14, [12, 69, 16], ⟨39, true, (370369/1000000)⟩⟩, ⟨.polynomial 16, [75, 71, 5], ⟨48, true, (324263/1000000)⟩⟩, ⟨.polynomial 18, [70, 68, 8], ⟨237, true, (17959/62500)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (17959/62500)⟩, ⟨48, true, (324263/1000000)⟩, ⟨39, true, (370369/1000000)⟩, ⟨34, true, (234653/500000)⟩, ⟨248, true, (30177/200000)⟩, ⟨67, true, (61183/500000)⟩, ⟨16, true, (95091/1000000)⟩, ⟨478, true, (138263/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨237, true, (17959/62500)⟩, ⟨48, true, (324263/1000000)⟩, ⟨39, true, (370369/1000000)⟩, ⟨34, true, (234653/500000)⟩, ⟨248, true, (30177/200000)⟩, ⟨67, true, (61183/500000)⟩, ⟨478, true, (138263/1000000)⟩, ⟨347, true, (210701/1000000)⟩, ⟨367, true, (3167/31250)⟩, ⟨179, true, (125391/1000000)⟩, ⟨369, true, (75999/500000)⟩, ⟨129, true, (18891/100000)⟩, ⟨37, true, (33121/200000)⟩, ⟨49, true, (60781/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [37, 34, 10], ⟨239, true, (168999/500000)⟩⟩, ⟨.polynomial 20, [48, 41, 47, 3, 23], ⟨13, true, (52461/500000)⟩⟩, ⟨.polynomial 27, [49, 13, 48, 1, 19], ⟨29, true, (63743/500000)⟩⟩, ⟨.polynomial 22, [6, 40, 47, 19, 26], ⟨346, true, (16057/100000)⟩⟩, ⟨.polynomial 30, [48, 3, 6, 41, 27], ⟨369, true, (19/125)⟩⟩, ⟨.polynomial 23, [13, 18, 29, 8, 0, 48, 20], ⟨379, true, (111771/1000000)⟩⟩, ⟨.polynomial 31, [53, 15, 5, 47, 3, 36, 26], ⟨127, true, (93257/1000000)⟩⟩, ⟨.polynomial 28, [19, 45, 1], ⟨39, true, (46297/125000)⟩⟩]
def state29 : List Endpoint := [⟨39, true, (46297/125000)⟩, ⟨127, true, (93257/1000000)⟩, ⟨379, true, (111771/1000000)⟩, ⟨369, true, (19/125)⟩, ⟨346, true, (16057/100000)⟩, ⟨29, true, (63743/500000)⟩, ⟨13, true, (52461/500000)⟩, ⟨239, true, (168999/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 24, [45, 42, 3], ⟨239, true, (169/500)⟩⟩, ⟨.polynomial 7, [9, 32], ⟨37, true, (165607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [33, 47, 54, 55, 2, 1], ⟨369, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [34, 48, 55, 56, 12, 15, 44], ⟨468, true, (31009/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [35, 49, 56, 57, 53, 5, 42], ⟨167, true, (18611/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [34, 20, 56, 3, 36, 31], ⟨237, false, (529981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [33, 20, 53, 57, 58, 10, 43], ⟨367, true, (20269/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [29, 39, 53, 20, 18, 11, 47], ⟨347, true, (210711/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (210711/1000000)⟩, ⟨367, true, (20269/200000)⟩, ⟨237, false, (529981/1000000)⟩, ⟨167, true, (18611/200000)⟩, ⟨468, true, (31009/200000)⟩, ⟨369, true, (76001/500000)⟩, ⟨37, true, (165607/1000000)⟩, ⟨239, true, (169/500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [30, 40, 54, 21, 17, 4, 42], ⟨478, true, (17283/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 2, 52, 54, 63, 15, 58], ⟨16, true, (23773/250000)⟩⟩, ⟨.polynomial 13, [8, 61, 2], ⟨34, true, (234659/500000)⟩⟩, ⟨.polynomial 14, [9, 57, 13], ⟨39, true, (185189/500000)⟩⟩, ⟨.polynomial 16, [63, 59, 3], ⟨48, true, (40533/125000)⟩⟩, ⟨.polynomial 18, [58, 56, 6], ⟨237, true, (57469/200000)⟩⟩, ⟨.polynomial 29, [59, 56, 11], ⟨239, true, (169001/500000)⟩⟩, ⟨.polynomial 19, [10, 32, 47], ⟨169, true, (155723/500000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (155723/500000)⟩, ⟨239, true, (169001/500000)⟩, ⟨237, true, (57469/200000)⟩, ⟨48, true, (40533/125000)⟩, ⟨39, true, (185189/500000)⟩, ⟨34, true, (234659/500000)⟩, ⟨16, true, (23773/250000)⟩, ⟨478, true, (17283/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨169, true, (155723/500000)⟩, ⟨239, true, (169001/500000)⟩, ⟨237, true, (57469/200000)⟩, ⟨48, true, (40533/125000)⟩, ⟨39, true, (185189/500000)⟩, ⟨34, true, (234659/500000)⟩, ⟨16, true, (23773/250000)⟩, ⟨478, true, (17283/125000)⟩, ⟨367, true, (20269/200000)⟩, ⟨468, true, (31009/200000)⟩, ⟨37, true, (165607/1000000)⟩, ⟨179, true, (125391/1000000)⟩, ⟨49, true, (60781/500000)⟩, ⟨46, false, (39199/62500)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 33, 37, 39, 47, 48, 49, 51, 52, 54, 55, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [30, 1, 4, 24, 14], ⟨369, true, (152003/1000000)⟩⟩, ⟨.polynomial 23, [9, 13, 16, 6, 0, 30, 14], ⟨379, true, (111773/1000000)⟩⟩, ⟨.polynomial 28, [12, 27, 0], ⟨39, true, (18519/50000)⟩⟩, ⟨.polynomial 32, [22, 1, 14], ⟨139, true, (82541/250000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (82541/250000)⟩, ⟨39, true, (18519/50000)⟩, ⟨379, true, (111773/1000000)⟩, ⟨369, true, (152003/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-18519/50000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-40533/125000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-82541/250000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-31009/200000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-155723/500000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-23773/250000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-57469/200000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-17283/125000),[])]
def factor18 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-111773/1000000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨39, true, (18519/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((18519/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (40533/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((40533/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (82541/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((82541/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (31009/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((31009/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (155723/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((155723/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (23773/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((23773/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (57469/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((57469/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (17283/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((17283/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (111773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((111773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((547/1250),(57143/100000)), ((114783/500000),(76857/200000)), ((711657/1000000),(434001/500000)), ((326/625),(105339/125000)), ((13229/20000),(434001/500000)), ((679607/1000000),(105339/125000)), ((23217/62500),(488833/1000000)), ((17903/125000),(220687/1000000)), ((547/2500),(43187/100000)), ((221263/500000),(59867/100000)), ((858577/1000000),1), ((17903/125000),(130879/250000)), ((276733/1000000),(31657/55000)), ((435819/500000),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(552231/1000000)), ((31/251),(31657/55000)), ((282663/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,13,true,(21991/40000)⟩, ⟨3,11,false,(552231/1000000)⟩, ⟨4,13,true,(282663/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(865741/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(552231/1000000)), ((45951/250000),(31657/55000)), ((159247/200000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(45951/250000)⟩, ⟨6,11,true,(134259/1000000)⟩, ⟨7,2,false,(874703/1000000)⟩, ⟨7,10,true,(387173/500000)⟩, ⟨8,13,true,(287729/500000)⟩, ⟨9,13,true,(297647/500000)⟩, ⟨10,5,false,(865741/1000000)⟩, ⟨10,13,true,(159247/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(865741/1000000)), ((9601/50000),(631281/1000000)), ((134607/1000000),(569367/1000000)), ((31/251),(175013/200000)), ((4159/10000),(220/251)), ((387173/500000),1), ((134259/1000000),(552231/1000000)), ((45951/250000),(31657/55000)), ((159247/200000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(134607/1000000)⟩, ⟨12,6,false,(817231/1000000)⟩, ⟨13,7,false,(131357/200000)⟩, ⟨14,6,true,(9601/50000)⟩, ⟨15,6,false,(631281/1000000)⟩, ⟨15,7,false,(569367/1000000)⟩, ⟨16,9,true,(4159/10000)⟩, ⟨17,8,false,(175013/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(865741/1000000)), ((290521/1000000),(63571/125000)), ((134607/1000000),(278089/1000000)), ((46949/250000),(57479/100000)), ((4159/10000),(81943/125000)), ((387173/500000),1), ((134259/1000000),(552231/1000000)), ((45951/250000),(31657/55000)), ((159247/200000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(46949/250000)⟩, ⟨19,8,false,(319263/500000)⟩, ⟨20,6,true,(290521/1000000)⟩, ⟨21,8,false,(57479/100000)⟩, ⟨22,9,false,(389461/500000)⟩, ⟨23,6,false,(63571/125000)⟩, ⟨23,7,false,(278089/1000000)⟩, ⟨24,9,false,(81943/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(872801/1000000)), ((23343/55000),(432511/500000)), ((23343/55000),(872801/1000000)), ((151977/250000),(432511/500000)), ((290521/1000000),(63571/125000)), ((134607/1000000),(278089/1000000)), ((46949/250000),(57479/100000)), ((4159/10000),(81943/125000)), ((387173/500000),1), ((134607/1000000),(552231/1000000)), ((188069/1000000),(31657/55000)), ((159247/200000),1)]
def cutGroup4 : List Cut := [⟨25,3,false,(865741/1000000)⟩, ⟨26,4,false,(874703/1000000)⟩, ⟨27,11,true,(134607/1000000)⟩, ⟨28,2,false,(872801/1000000)⟩, ⟨29,4,false,(872801/1000000)⟩, ⟨30,3,false,(432511/500000)⟩, ⟨31,5,false,(432511/500000)⟩, ⟨32,12,true,(188069/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((203729/500000),(573787/1000000)), ((188069/1000000),(193279/500000)), ((76029/125000),(872801/1000000)), ((458167/1000000),(432511/500000)), ((295483/500000),(872801/1000000)), ((151977/250000),(432511/500000)), ((290521/1000000),(63571/125000)), ((134607/1000000),(278089/1000000)), ((46949/250000),(57479/100000)), ((4159/10000),(81943/125000)), ((387173/500000),1), ((134607/1000000),(552231/1000000)), ((188069/1000000),(31657/55000)), ((159247/200000),1)]
def cutGroup5 : List Cut := [⟨33,1,true,(188069/1000000)⟩, ⟨34,3,true,(454523/1000000)⟩, ⟨35,4,true,(454523/1000000)⟩, ⟨36,3,true,(458167/1000000)⟩, ⟨37,0,false,(573787/1000000)⟩, ⟨37,4,true,(295483/500000)⟩, ⟨0,0,true,(203729/500000)⟩, ⟨0,1,false,(193279/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(871923/1000000)), ((458167/1000000),(432511/500000)), ((295483/500000),(872801/1000000)), ((324021/500000),(432511/500000)), ((290521/1000000),(63571/125000)), ((134607/1000000),(278089/1000000)), ((46949/250000),(57479/100000)), ((4159/10000),(81943/125000)), ((20853/25000),1), ((138899/1000000),(270379/500000)), ((813/4000),(31657/55000)), ((159247/200000),1)]
def cutGroup6 : List Cut := [⟨0,2,true,(84289/125000)⟩, ⟨1,1,true,(813/4000)⟩, ⟨1,5,true,(324021/500000)⟩, ⟨3,11,false,(270379/500000)⟩, ⟨5,12,true,(813/4000)⟩, ⟨6,11,true,(138899/1000000)⟩, ⟨7,2,false,(871923/1000000)⟩, ⟨7,10,true,(20853/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(871923/1000000)), ((458167/1000000),(432511/500000)), ((295483/500000),(872801/1000000)), ((324021/500000),(861101/1000000)), ((345489/1000000),(63571/125000)), ((139081/1000000),(278089/1000000)), ((205007/1000000),(220373/500000)), ((107431/250000),(81943/125000)), ((20853/25000),1), ((138899/1000000),(270379/500000)), ((130119/500000),(31657/55000)), ((209139/250000),1)]
def cutGroup7 : List Cut := [⟨10,5,false,(861101/1000000)⟩, ⟨10,13,true,(209139/250000)⟩, ⟨11,7,true,(139081/1000000)⟩, ⟨13,12,true,(130119/500000)⟩, ⟨16,9,true,(107431/250000)⟩, ⟨18,8,true,(205007/1000000)⟩, ⟨20,6,true,(345489/1000000)⟩, ⟨21,8,false,(220373/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((203729/500000),(573787/1000000)), ((813/4000),(193279/500000)), ((84289/125000),(174239/200000)), ((458167/1000000),(861101/1000000)), ((295483/500000),(174239/200000)), ((324021/500000),(861101/1000000)), ((345489/1000000),(7789/15625)), ((139081/1000000),(239771/1000000)), ((205007/1000000),(220373/500000)), ((107431/250000),(152287/250000)), ((20853/25000),1), ((139081/1000000),(270379/500000)), ((130119/500000),(31657/55000)), ((209139/250000),1)]
def cutGroup8 : List Cut := [⟨23,6,false,(7789/15625)⟩, ⟨23,7,false,(239771/1000000)⟩, ⟨24,9,false,(152287/250000)⟩, ⟨25,3,false,(861101/1000000)⟩, ⟨26,4,false,(871923/1000000)⟩, ⟨27,11,true,(139081/1000000)⟩, ⟨28,2,false,(174239/200000)⟩, ⟨29,4,false,(174239/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((26421/62500),(573001/1000000)), ((211209/1000000),(76857/200000)), ((84289/125000),(174239/200000)), ((245729/500000),(42389/50000)), ((627803/1000000),(174239/200000)), ((324021/500000),(42389/50000)), ((345489/1000000),(7789/15625)), ((139081/1000000),(239771/1000000)), ((205007/1000000),(220373/500000)), ((107431/250000),(152287/250000)), ((20853/25000),1), ((139081/1000000),(270379/500000)), ((130119/500000),(31657/55000)), ((209139/250000),1)]
def cutGroup9 : List Cut := [⟨30,3,false,(42389/50000)⟩, ⟨31,5,false,(42389/50000)⟩, ⟨33,1,true,(211209/1000000)⟩, ⟨34,3,true,(245729/500000)⟩, ⟨37,0,false,(573001/1000000)⟩, ⟨37,4,true,(627803/1000000)⟩, ⟨0,0,true,(26421/62500)⟩, ⟨0,1,false,(76857/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((26421/62500),(573001/1000000)), ((547/2500),(76857/200000)), ((698119/1000000),(27129/31250)), ((245729/500000),(42389/50000)), ((627803/1000000),(174239/200000)), ((664743/1000000),(42389/50000)), ((345489/1000000),(7789/15625)), ((139081/1000000),(239771/1000000)), ((205007/1000000),(220373/500000)), ((107431/250000),(152287/250000)), ((858577/1000000),1), ((142551/1000000),(130879/250000)), ((130119/500000),(31657/55000)), ((435819/500000),1)]
def cutGroup10 : List Cut := [⟨0,2,true,(698119/1000000)⟩, ⟨1,1,true,(547/2500)⟩, ⟨1,5,true,(664743/1000000)⟩, ⟨3,11,false,(130879/250000)⟩, ⟨6,11,true,(142551/1000000)⟩, ⟨7,2,false,(27129/31250)⟩, ⟨7,10,true,(858577/1000000)⟩, ⟨10,13,true,(435819/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((547/1250),(573001/1000000)), ((547/2500),(76857/200000)), ((711657/1000000),(27129/31250)), ((245729/500000),(42389/50000)), ((627803/1000000),(174239/200000)), ((664743/1000000),(42389/50000)), ((23217/62500),(7789/15625)), ((17903/125000),(239771/1000000)), ((547/2500),(43187/100000)), ((221263/500000),(152287/250000)), ((858577/1000000),1), ((142551/1000000),(130879/250000)), ((276733/1000000),(31657/55000)), ((435819/500000),1)]
def cutGroup11 : List Cut := [⟨11,7,true,(17903/125000)⟩, ⟨13,12,true,(276733/1000000)⟩, ⟨16,9,true,(221263/500000)⟩, ⟨18,8,true,(547/2500)⟩, ⟨20,6,true,(23217/62500)⟩, ⟨21,8,false,(43187/100000)⟩, ⟨23,0,true,(547/1250)⟩, ⟨23,2,true,(711657/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((547/1250),(573001/1000000)), ((547/2500),(76857/200000)), ((711657/1000000),(434001/500000)), ((245729/500000),(105339/125000)), ((627803/1000000),(434001/500000)), ((664743/1000000),(42389/50000)), ((23217/62500),(488833/1000000)), ((17903/125000),(220687/1000000)), ((547/2500),(43187/100000)), ((221263/500000),(59867/100000)), ((858577/1000000),1), ((17903/125000),(130879/250000)), ((276733/1000000),(31657/55000)), ((435819/500000),1)]
def cutGroup12 : List Cut := [⟨23,6,false,(488833/1000000)⟩, ⟨23,7,false,(220687/1000000)⟩, ⟨24,9,false,(59867/100000)⟩, ⟨26,4,false,(27129/31250)⟩, ⟨27,11,true,(17903/125000)⟩, ⟨28,2,false,(434001/500000)⟩, ⟨29,4,false,(434001/500000)⟩, ⟨30,3,false,(105339/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨31,5,false,(105339/125000)⟩, ⟨33,1,true,(114783/500000)⟩, ⟨33,5,true,(679607/1000000)⟩, ⟨34,3,true,(326/625)⟩, ⟨37,0,false,(57143/100000)⟩, ⟨37,4,true,(13229/20000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAEQ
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact coordinate_bounds p hs hstate32

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) false, Bracket.fact (8,0,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,6) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (0,4,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-821247137/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-31014581/125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) true) := by
    apply Bracket.fact_intro (0,6,8) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
            [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((-42335809593/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-41716205759/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-62110151/27500000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-42613266959/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((1398012627/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11410237827/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((121065386011/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-86222170461/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-211743967791/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-24972957531/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-381680964169/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1533316049031/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-66005274669/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-43148211999/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-18850417563/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-131816445801/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2358566855511/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-22910415137/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (7,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    apply Bracket.fact_intro (2,4,6) false
    change sarea (W 2) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,4,6) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,2,4)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
          [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((67567960337/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (2,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    change sarea (W 2) (W 5) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,6) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((66069540531/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (2,5,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb22
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht22⟩
    have hl := p.domain.triangle_checked (t := (0,2,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
          [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((140107643669/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb23 := (Bracket.fact (8,0,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,2,7) false) := by
    apply Bracket.fact_intro (9,2,7) false
    change sarea (W 9) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (9,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (9,2,7) true) :: tb23
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,7) true hp,ht23⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((159609/250000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb24 := (Bracket.fact (9,2,7) false) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨139, false, (3680991586223/5500000000000)⟩, ⟨134, false, (105339/125000)⟩, ⟨129, false, (150010609167/275000000000)⟩, ⟨256, false, (6169088937/31250000000)⟩, ⟨125, false, (98989890063/125000000000)⟩, ⟨248, false, (8420458403/15625000000)⟩, ⟨239, false, (159609/250000)⟩, ⟨237, false, (9555312003/25000000000)⟩, ⟨236, false, (35223631383/250000000000)⟩, ⟨235, false, (159609/250000)⟩, ⟨234, false, (16813052451/31250000000)⟩, ⟨56, false, (290591411611/500000000000)⟩, ⟨34, false, (201725829641/250000000000)⟩, ⟨29, false, (108591502979/220000000000)⟩, ⟨25, false, (66069540531/100000000000)⟩, ⟨24, false, (67567960337/100000000000)⟩, ⟨23, false, (9120537087/25000000000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (1533316049031/5500000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨145, true, (19661/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (211743967791/1000000000000)⟩, ⟨135, true, (83668369827/125000000000)⟩, ⟨349, true, (735847308791/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (271228303993/500000000000)⟩, ⟨345, true, (65999/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (94342749521/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (130769347397/250000000000)⟩, ⟨249, true, (413019713619/1100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (123777456001/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (48274170359/250000000000)⟩, ⟨37, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (68296721399/100000000000)⟩, ⟨34, true, (124344797/250000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (57110443/125000000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (3680991586223/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((3680991586223/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (105339/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((105339/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (150010609167/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((150010609167/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (6169088937/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((6169088937/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (98989890063/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((98989890063/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (8420458403/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((8420458403/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (159609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((159609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (9555312003/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((9555312003/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (35223631383/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((35223631383/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (159609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((159609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (16813052451/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((16813052451/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (290591411611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((290591411611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (201725829641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((201725829641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (108591502979/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((108591502979/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (66069540531/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((66069540531/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (67567960337/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((67567960337/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (9120537087/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((9120537087/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (1533316049031/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1533316049031/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (19661/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-19661/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (211743967791/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-211743967791/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (83668369827/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-83668369827/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (735847308791/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-735847308791/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (271228303993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-271228303993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (65999/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-65999/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (94342749521/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-94342749521/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (130769347397/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-130769347397/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (413019713619/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-413019713619/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (123777456001/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-123777456001/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (48274170359/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-48274170359/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (68296721399/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-68296721399/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (124344797/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-124344797/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (57110443/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-57110443/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [[(-1,[23, 246]), (-1,[24, 236]), (1,[26, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [[(-1,[24, 268]), (1,[26, 248]), (-1,[28, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (-1,[237, 249]), (1,[239, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (-1,[36, 358]), (1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(-1,[26, 368]), (-1,[36, 268]), (1,[68, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(1,[26, 468]), (-1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(-1,[246, 38]), (1,[468, 23]), (-1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(-1,[36, 248]), (-1,[368, 24]), (1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 5 6
def clause : Clause := [[(-1,[35, 126]), (-1,[356, 12]), (1,[56, 123]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 4 1 7
def clause : Clause := [[(-1,[14, 279]), (1,[147, 29]), (-1,[17, 249]), (-1,[47, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 2 4 7
def clause : Clause := [[(-1,[24, 137]), (-1,[247, 13]), (-1,[47, 123]), (1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 2 3 7 9
def clause : Clause := [[(-1,[237, 469]), (-1,[379, 246]), (-1,[279, 346]), (1,[239, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 1 0 2 4 9
def clause : Clause := [[(-1,[24, 159]), (-1,[249, 15]), (1,[49, 125]), (-1,[29, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 2 3 4
def clause : Clause := [[(-1,[23, 147]), (-1,[234, 17]), (1,[34, 127]), (-1,[24, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 9 0 4 6 7
def clause : Clause := [[(1,[46, 179]), (-1,[467, 19]), (-1,[67, 149]), (-1,[47, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (1,[46]), (1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,0,1,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [[(1,[26, 346]), (-1,[36, 246]), (-1,[46, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(-1,[36, 468]), (-1,[46, 368]), (1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,2,3,4,8⟩
def clause : Clause := [[(1,[236, 468]), (-1,[246, 368]), (-1,[268, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 52, 42], ⟨26, false, (89411/500000)⟩⟩, ⟨.polynomial 1, [43, 36, 26], ⟨235, true, (397743/1000000)⟩⟩, ⟨.polynomial 1, [11, 44, 37], ⟨356, false, (113109/250000)⟩⟩, ⟨.polynomial 2, [8, 41, 35], ⟨468, false, (35291/100000)⟩⟩, ⟨.polynomial 3, [63, 52, 61, 57, 18], ⟨13, true, (135407/1000000)⟩⟩, ⟨.polynomial 4, [58, 54, 56, 55, 17], ⟨57, true, (100971/1000000)⟩⟩, ⟨.polynomial 5, [65, 44, 64, 48, 16], ⟨26, true, (63601/500000)⟩⟩, ⟨.polynomial 5, [66, 45, 65, 49, 6], ⟨234, true, (382711/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (382711/1000000)⟩, ⟨26, true, (63601/500000)⟩, ⟨57, true, (100971/1000000)⟩, ⟨13, true, (135407/1000000)⟩, ⟨468, false, (35291/100000)⟩, ⟨356, false, (113109/250000)⟩, ⟨235, true, (397743/1000000)⟩, ⟨26, false, (89411/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [67, 45, 63, 0, 23], ⟨239, true, (313067/1000000)⟩⟩, ⟨.polynomial 7, [67, 41, 65, 47, 8], ⟨248, true, (382711/1000000)⟩⟩, ⟨.polynomial 8, [2, 41, 51, 47, 16], ⟨247, true, (27479/125000)⟩⟩, ⟨.polynomial 9, [50, 43, 49, 45, 16], ⟨126, true, (6877/40000)⟩⟩, ⟨.polynomial 10, [66, 54, 64, 4, 28], ⟨346, true, (224351/1000000)⟩⟩, ⟨.polynomial 11, [66, 55, 65, 11, 29], ⟨356, true, (275493/1000000)⟩⟩, ⟨.polynomial 12, [73, 38, 67, 54, 23], ⟨38, true, (4379/31250)⟩⟩, ⟨.polynomial 13, [68, 43, 0, 45, 27], ⟨358, true, (50819/500000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (50819/500000)⟩, ⟨38, true, (4379/31250)⟩, ⟨356, true, (275493/1000000)⟩, ⟨346, true, (224351/1000000)⟩, ⟨126, true, (6877/40000)⟩, ⟨247, true, (27479/125000)⟩, ⟨248, true, (382711/1000000)⟩, ⟨239, true, (313067/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [69, 38, 68, 0, 13], ⟨38, true, (80639/500000)⟩⟩, ⟨.polynomial 15, [74, 37, 62, 56, 19], ⟨14, true, (15171/125000)⟩⟩, ⟨.polynomial 16, [13, 36, 63, 44, 18], ⟨15, true, (55913/500000)⟩⟩, ⟨.polynomial 17, [58, 37, 52, 40, 23], ⟨149, true, (128093/1000000)⟩⟩, ⟨.polynomial 18, [13, 42, 72, 52, 28], ⟨68, true, (36337/250000)⟩⟩, ⟨.polynomial 19, [20, 17, 0, 59, 53], ⟨46, false, (266617/500000)⟩⟩, ⟨.polynomial 20, [60, 5, 54, 76, 12, 74, 38], ⟨468, true, (33183/125000)⟩⟩, ⟨.polynomial 21, [64, 70, 54, 76, 14, 17, 37], ⟨379, true, (183251/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (183251/1000000)⟩, ⟨468, true, (33183/125000)⟩, ⟨46, false, (266617/500000)⟩, ⟨68, true, (36337/250000)⟩, ⟨149, true, (128093/1000000)⟩, ⟨15, true, (55913/500000)⟩, ⟨14, true, (15171/125000)⟩, ⟨38, true, (80639/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [76, 14, 46, 82, 7, 62, 34], ⟨68, true, (173007/1000000)⟩⟩, ⟨.polynomial 23, [78, 13, 11, 82, 77, 61, 36], ⟨123, true, (16491/50000)⟩⟩, ⟨.polynomial 24, [56, 19, 76, 68, 79, 64, 29], ⟨34, true, (99553/200000)⟩⟩, ⟨.polynomial 25, [9, 58, 73, 64, 76, 60, 40], ⟨147, true, (73089/500000)⟩⟩, ⟨.polynomial 26, [86, 51, 17, 23, 77, 2, 29], ⟨27, true, (122141/1000000)⟩⟩, ⟨.polynomial 27, [70, 48, 5, 67, 60, 16, 35], ⟨467, true, (36241/200000)⟩⟩, ⟨.polynomial 28, [88, 48, 67, 11, 85, 51, 34], ⟨49, true, (20261/125000)⟩⟩, ⟨.polynomial 29, [90, 3, 23, 77, 89, 54, 43], ⟨127, true, (147311/1000000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (147311/1000000)⟩, ⟨49, true, (20261/125000)⟩, ⟨467, true, (36241/200000)⟩, ⟨27, true, (122141/1000000)⟩, ⟨147, true, (73089/500000)⟩, ⟨34, true, (99553/200000)⟩, ⟨123, true, (16491/50000)⟩, ⟨68, true, (173007/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨127, true, (147311/1000000)⟩, ⟨49, true, (20261/125000)⟩, ⟨467, true, (36241/200000)⟩, ⟨27, true, (122141/1000000)⟩, ⟨147, true, (73089/500000)⟩, ⟨34, true, (99553/200000)⟩, ⟨68, true, (173007/1000000)⟩, ⟨468, true, (33183/125000)⟩, ⟨46, false, (266617/500000)⟩, ⟨149, true, (128093/1000000)⟩, ⟨14, true, (15171/125000)⟩, ⟨346, true, (224351/1000000)⟩, ⟨247, true, (27479/125000)⟩, ⟨26, true, (63601/500000)⟩, ⟨13, true, (135407/1000000)⟩, ⟨468, false, (35291/100000)⟩, ⟨26, false, (89411/500000)⟩, ⟨134, false, (105339/125000)⟩, ⟨129, false, (150010609167/275000000000)⟩, ⟨248, false, (8420458403/15625000000)⟩, ⟨237, false, (9555312003/25000000000)⟩, ⟨234, false, (16813052451/31250000000)⟩, ⟨29, false, (108591502979/220000000000)⟩, ⟨23, false, (9120537087/25000000000)⟩, ⟨169, true, (279/1000)⟩, ⟨469, true, (1533316049031/5500000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (735847308791/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (271228303993/500000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (413019713619/1100000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (57110443/125000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 19, 21, 25, 27, 28, 31, 33, 34, 37, 39, 42, 45, 48, 49, 51, 54, 55, 59, 60, 61, 63, 64, 69, 70, 74, 75, 76, 77, 81, 84, 89, 90] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [2, 38, 37, 9, 39, 24, 8], ⟨179, true, (102603/1000000)⟩⟩, ⟨.polynomial 31, [14, 41, 36], ⟨23, true, (156601/500000)⟩⟩, ⟨.polynomial 32, [18, 10, 36], ⟨24, false, (38691/62500)⟩⟩, ⟨.polynomial 32, [45, 19, 37], ⟨46, true, (371061/1000000)⟩⟩, ⟨.polynomial 33, [17, 10, 36], ⟨28, true, (393209/1000000)⟩⟩, ⟨.polynomial 34, [8, 41, 36], ⟨29, true, (308141/1000000)⟩⟩, ⟨.polynomial 35, [41, 40, 17], ⟨234, true, (410351/1000000)⟩⟩, ⟨.polynomial 36, [7, 38, 6], ⟨129, true, (171457/500000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (171457/500000)⟩, ⟨234, true, (410351/1000000)⟩, ⟨29, true, (308141/1000000)⟩, ⟨28, true, (393209/1000000)⟩, ⟨46, true, (371061/1000000)⟩, ⟨24, false, (38691/62500)⟩, ⟨23, true, (156601/500000)⟩, ⟨179, true, (102603/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [6, 28], ⟨27, true, (196183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [32, 44, 49, 22, 14, 2], ⟨346, true, (28937/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,9, true⟩, [7, 22, 49, 1, 4, 11], ⟨79, true, (48829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [8, 23, 50, 2, 49, 3, 20], ⟨179, true, (28333/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,4, false⟩, [34, 43, 1, 3, 54, 45], ⟨247, true, (58829/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,6, true⟩, [35, 44, 2, 4, 9, 47, 38], ⟨467, true, (219231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [35, 4, 48, 49, 55, 28, 24], ⟨16, true, (105233/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [34, 22, 47, 49, 57, 10], ⟨26, true, (146701/1000000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (146701/1000000)⟩, ⟨16, true, (105233/1000000)⟩, ⟨467, true, (219231/1000000)⟩, ⟨247, true, (58829/250000)⟩, ⟨179, true, (28333/200000)⟩, ⟨79, true, (48829/500000)⟩, ⟨346, true, (28937/125000)⟩, ⟨27, true, (196183/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [35, 23, 48, 50, 37, 45], ⟨346, false, (336277/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [35, 5, 48, 17, 10, 47, 45], ⟨347, true, (351521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [35, 22, 45, 0, 58, 14, 3], ⟨67, true, (128789/1000000)⟩⟩, ⟨.polynomial 38, [10, 58, 6], ⟨24, true, (524499/1000000)⟩⟩, ⟨.polynomial 39, [4, 26, 52], ⟨28, true, (103177/250000)⟩⟩, ⟨.polynomial 40, [60, 2, 7], ⟨46, true, (22051/50000)⟩⟩, ⟨.polynomial 7, [2, 54, 1, 56, 41], ⟨26, true, (80867/500000)⟩⟩, ⟨.polynomial 41, [39, 6, 63, 57, 1], ⟨236, false, (116741/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, false, (116741/1000000)⟩, ⟨26, true, (80867/500000)⟩, ⟨46, true, (22051/50000)⟩, ⟨28, true, (103177/250000)⟩, ⟨24, true, (524499/1000000)⟩, ⟨67, true, (128789/1000000)⟩, ⟨347, true, (351521/1000000)⟩, ⟨346, false, (336277/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨236, false, (116741/1000000)⟩, ⟨26, true, (80867/500000)⟩, ⟨46, true, (22051/50000)⟩, ⟨468, false, (35291/100000)⟩, ⟨26, false, (89411/500000)⟩, ⟨23, false, (9120537087/25000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 39, 40, 47, 50, 56, 58, 64] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [1, 6, 9, 7, 0], ⟨68, true, (20293/100000)⟩⟩, ⟨.polynomial 19, [3, 8, 0, 9, 4], ⟨26, true, (33939/200000)⟩⟩, ⟨.polynomial 19, [4, 9, 1, 10, 6], ⟨468, true, (334899/1000000)⟩⟩, ⟨.polynomial 19, [7, 6, 5, 10, 11], ⟨68, false, (118781/500000)⟩⟩, ⟨.polynomial 42, [13, 1, 6, 10, 0], ⟨346, true, (151877/500000)⟩⟩, ⟨.polynomial 43, [13, 11, 12, 0, 8], ⟨236, true, (104553/1000000)⟩⟩, ⟨.polynomial 31, [4, 15, 0], ⟨23, true, (22953/62500)⟩⟩]
def state7 : List Endpoint := [⟨23, true, (22953/62500)⟩, ⟨236, true, (104553/1000000)⟩, ⟨346, true, (151877/500000)⟩, ⟨68, false, (118781/500000)⟩, ⟨468, true, (334899/1000000)⟩, ⟨26, true, (33939/200000)⟩, ⟨68, true, (20293/100000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEQ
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  exact false_of_endpoints (index := areaIndex (0,2,3))
    (l := 0) (u := 12) (low := (22953/62500)) (high := (9120537087/25000000000))
    hstate7 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAEQ
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmmm
