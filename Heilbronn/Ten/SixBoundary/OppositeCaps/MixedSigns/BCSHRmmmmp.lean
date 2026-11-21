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

/-! The scalar contradiction of the BC/SH route rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmmp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (7,3,5) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (7,3,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 5, .central true, .central false, false, true⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb22 := (Bracket.fact (2,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 4 6 7
def clause : Clause := [[(-1,[246, 37]), (1,[467, 23]), (-1,[267, 34]), (-1,[247, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(-1,[246, 39]), (1,[469, 23]), (-1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 6 7 8
def clause : Clause := [[(-1,[267, 38]), (1,[678, 23]), (-1,[278, 36]), (-1,[268, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 8 0 3 5 6
def clause : Clause := [[(-1,[35, 268]), (1,[356, 28]), (-1,[56, 238]), (-1,[36, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 1 8 0 2 3 6
def clause : Clause := [[(1,[23, 168]), (-1,[236, 18]), (-1,[36, 128]), (-1,[26, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (7,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (-1,[679, 45]), (1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 2 3 4 9
def clause : Clause := [[(-1,[234, 69]), (-1,[349, 26]), (-1,[249, 36]), (1,[239, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (1,[356, 24]), (-1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (1,[367, 24]), (-1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 9 0 4 1 7
def clause : Clause := [[(-1,[14, 679]), (-1,[147, 69]), (-1,[17, 469]), (1,[47, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 7 9 3 4 1 6
def clause : Clause := [[(-1,[134, 679]), (1,[146, 379]), (-1,[136, 479]), (-1,[346, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,3,4,6,7⟩
def clause : Clause := [[(-1,[234, 267]), (1,[236, 247]), (-1,[237, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(-1,[139, 679]), (-1,[369, 179]), (1,[379, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,2,3,4)
def clause : Clause := [[(1,[23]), (1,[34]), (-1,[24]), (-1,[234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    signed_clause hs C96.terms (by
      have h := p.upper_area.2
      norm_num [C96.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 83, 63], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [91, 78, 89, 85, 18], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [66, 48, 63, 49, 5], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [67, 49, 64, 50, 13], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 3, [92, 37, 73, 63, 8], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 4, [52, 36, 49, 39, 6], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 5, [53, 30, 47, 39, 8], ⟨146, true, (3269/15625)⟩⟩, ⟨.polynomial 6, [75, 57, 74, 58, 6], ⟨689, true, (69917/500000)⟩⟩]
def state0 : List Endpoint := [⟨689, true, (69917/500000)⟩, ⟨146, true, (3269/15625)⟩, ⟨137, true, (137151/1000000)⟩, ⟨14, true, (22731/200000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨234, true, (11851/125000)⟩, ⟨13, true, (11851/125000)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 90, 60, 93, 65, 91, 27], ⟨467, true, (133729/1000000)⟩⟩, ⟨.polynomial 8, [67, 89, 59, 94, 64, 92, 28], ⟨469, true, (173641/1000000)⟩⟩, ⟨.polynomial 9, [62, 91, 59, 93, 61, 92, 29], ⟨678, true, (99779/1000000)⟩⟩, ⟨.polynomial 10, [70, 86, 45, 100, 68, 88, 22], ⟨127, true, (7279/62500)⟩⟩, ⟨.polynomial 11, [9, 84, 59, 99, 71, 95, 21], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 12, [61, 99, 92, 74, 97, 69, 27], ⟨258, true, (23799/200000)⟩⟩, ⟨.polynomial 13, [98, 65, 90, 75, 97, 0, 30], ⟨356, true, (132881/1000000)⟩⟩, ⟨.polynomial 14, [91, 49, 43, 10, 90, 8, 16], ⟨67, true, (97247/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (97247/1000000)⟩, ⟨356, true, (132881/1000000)⟩, ⟨258, true, (23799/200000)⟩, ⟨46, true, (13297/100000)⟩, ⟨127, true, (7279/62500)⟩, ⟨678, true, (99779/1000000)⟩, ⟨469, true, (173641/1000000)⟩, ⟨467, true, (133729/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [42, 63, 55, 53, 58, 50, 16], ⟨357, true, (128681/1000000)⟩⟩, ⟨.polynomial 16, [37, 54, 43, 10, 44, 51, 17], ⟨567, true, (9391/100000)⟩⟩, ⟨.polynomial 17, [81, 88, 101, 71, 105, 14, 37], ⟨168, true, (25273/250000)⟩⟩, ⟨.polynomial 18, [3, 85, 39], ⟨69, true, (283247/1000000)⟩⟩, ⟨.polynomial 19, [78, 72, 11], ⟨247, true, (319729/1000000)⟩⟩, ⟨.polynomial 20, [79, 71, 11], ⟨249, true, (359641/1000000)⟩⟩, ⟨.polynomial 21, [76, 73, 3], ⟨128, true, (71773/250000)⟩⟩, ⟨.polynomial 22, [75, 74, 12], ⟨278, true, (285779/1000000)⟩⟩]
def state2 : List Endpoint := [⟨278, true, (285779/1000000)⟩, ⟨128, true, (71773/250000)⟩, ⟨249, true, (359641/1000000)⟩, ⟨247, true, (319729/1000000)⟩, ⟨69, true, (283247/1000000)⟩, ⟨168, true, (25273/250000)⟩, ⟨567, true, (9391/100000)⟩, ⟨357, true, (128681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 74, 16], ⟨289, true, (162917/500000)⟩⟩, ⟨.polynomial 24, [19, 64, 47], ⟨139, true, (323151/1000000)⟩⟩, ⟨.polynomial 25, [88, 45], ⟨37, true, (80399/500000)⟩⟩, ⟨.polynomial 26, [6, 45], ⟨47, true, (26019/250000)⟩⟩, ⟨.polynomial 27, [4, 44], ⟨78, true, (124987/1000000)⟩⟩, ⟨.polynomial 28, [8, 37], ⟨347, true, (22691/200000)⟩⟩, ⟨.polynomial 29, [120], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 30, [68], ⟨134, false, (721/1000)⟩⟩]
def state3 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨347, true, (22691/200000)⟩, ⟨78, true, (124987/1000000)⟩, ⟨47, true, (26019/250000)⟩, ⟨37, true, (80399/500000)⟩, ⟨139, true, (323151/1000000)⟩, ⟨289, true, (162917/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [], ⟨238, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, false⟩, [52, 96, 116, 120, 48, 45], ⟨69, false, (602633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [53, 97, 117, 121, 113, 94, 82], ⟨456, true, (82423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [54, 98, 118, 122, 30, 94, 82], ⟨146, true, (247021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [55, 99, 119, 123, 8, 15, 6], ⟨467, true, (152363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [56, 100, 120, 124, 115, 15, 82], ⟨469, true, (235717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [57, 101, 121, 125, 112, 24, 81], ⟨568, true, (138489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [58, 102, 122, 126, 110, 27, 33], ⟨167, true, (26877/250000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (26877/250000)⟩, ⟨568, true, (138489/1000000)⟩, ⟨469, true, (235717/1000000)⟩, ⟨467, true, (152363/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨456, true, (82423/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨238, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (26877/250000)⟩, ⟨568, true, (138489/1000000)⟩, ⟨469, true, (235717/1000000)⟩, ⟨467, true, (152363/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨456, true, (82423/500000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (124987/1000000)⟩, ⟨47, true, (26019/250000)⟩, ⟨37, true, (80399/500000)⟩, ⟨139, true, (323151/1000000)⟩, ⟨289, true, (162917/500000)⟩, ⟨278, true, (285779/1000000)⟩, ⟨128, true, (71773/250000)⟩, ⟨69, true, (283247/1000000)⟩, ⟨567, true, (9391/100000)⟩, ⟨357, true, (128681/1000000)⟩, ⟨67, true, (97247/1000000)⟩, ⟨356, true, (132881/1000000)⟩, ⟨46, true, (13297/100000)⟩, ⟨14, true, (22731/200000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨13, true, (11851/125000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 27, 35, 36, 38, 40, 41, 42, 44, 45, 46, 47, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 98, 101, 103, 104, 105, 106, 109, 110, 111, 113, 115, 117, 119, 123, 124, 125, 127, 128, 129, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [40, 73, 84, 87, 78, 16, 24], ⟨168, true, (135961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [41, 74, 85, 88, 11, 16, 59], ⟨678, true, (14123/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [42, 75, 86, 89, 77, 16, 58], ⟨689, true, (182873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [42, 74, 25, 90, 41, 37], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [39, 23, 85, 16, 43, 13, 35], ⟨247, false, (117437/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 23, 25, 86, 82, 53, 49], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [12, 47, 82, 26, 89, 11, 59], ⟨457, true, (132791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [37, 11, 77, 78, 16, 72], ⟨346, true, (61831/500000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (61831/500000)⟩, ⟨457, true, (132791/1000000)⟩, ⟨179, true, (60987/500000)⟩, ⟨247, false, (117437/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨689, true, (182873/1000000)⟩, ⟨678, true, (14123/100000)⟩, ⟨168, true, (135961/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [38, 12, 78, 79, 37, 34], ⟨169, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [4, 12, 78, 80, 97, 32, 88], ⟨16, true, (96271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [5, 13, 79, 81, 40, 62], ⟨146, false, (292061/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 61, 63, 4, 97, 96, 36], ⟨37, true, (173337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [39, 62, 64, 5, 76, 73, 36], ⟨378, true, (94411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [39, 7, 64, 65, 35, 3, 30], ⟨67, true, (67129/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [40, 8, 65, 66, 79, 27], ⟨137, true, (142153/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [6, 56, 9, 15, 80, 7, 78], ⟨347, true, (94153/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (94153/500000)⟩, ⟨137, true, (142153/1000000)⟩, ⟨67, true, (67129/500000)⟩, ⟨378, true, (94411/1000000)⟩, ⟨37, true, (173337/1000000)⟩, ⟨146, false, (292061/500000)⟩, ⟨16, true, (96271/1000000)⟩, ⟨169, false, (51451/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [7, 57, 10, 16, 78, 37, 76], ⟨357, true, (162359/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [8, 58, 11, 17, 76, 45], ⟨137, false, (75931/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 59, 12, 18, 73, 23, 71], ⟨457, true, (35913/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 60, 13, 19, 68, 20, 64], ⟨578, true, (34351/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 8,9, false⟩, [11, 61, 14, 20, 62, 17], ⟨789, true, (93783/1000000)⟩⟩, ⟨.polynomial 32, [9, 102, 4], ⟨35, true, (53587/125000)⟩⟩, ⟨.polynomial 33, [10, 98, 79], ⟨39, true, (359337/1000000)⟩⟩, ⟨.polynomial 34, [34, 104, 4], ⟨45, true, (42591/125000)⟩⟩]
def state7 : List Endpoint := [⟨45, true, (42591/125000)⟩, ⟨39, true, (359337/1000000)⟩, ⟨35, true, (53587/125000)⟩, ⟨789, true, (93783/1000000)⟩, ⟨578, true, (34351/250000)⟩, ⟨457, true, (35913/250000)⟩, ⟨137, false, (75931/200000)⟩, ⟨357, true, (162359/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [105, 10, 42], ⟨56, true, (20073/62500)⟩⟩, ⟨.polynomial 36, [106, 35, 5], ⟨58, true, (355391/1000000)⟩⟩, ⟨.polynomial 37, [12, 102, 67], ⟨69, true, (160129/500000)⟩⟩, ⟨.polynomial 38, [98, 97, 31], ⟨124, true, (433021/1000000)⟩⟩, ⟨.polynomial 39, [99, 97, 31], ⟨247, true, (338363/1000000)⟩⟩, ⟨.polynomial 40, [100, 96, 31], ⟨249, true, (421717/1000000)⟩⟩, ⟨.polynomial 41, [100, 98, 29], ⟨128, true, (321961/1000000)⟩⟩, ⟨.polynomial 42, [100, 99, 29], ⟨278, true, (32723/100000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (32723/100000)⟩, ⟨128, true, (321961/1000000)⟩, ⟨249, true, (421717/1000000)⟩, ⟨247, true, (338363/1000000)⟩, ⟨124, true, (433021/1000000)⟩, ⟨69, true, (160129/500000)⟩, ⟨58, true, (355391/1000000)⟩, ⟨56, true, (20073/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [100, 99, 29], ⟨289, true, (368873/1000000)⟩⟩, ⟨.polynomial 44, [18, 90, 27], ⟨139, true, (357127/1000000)⟩⟩, ⟨.polynomial 45, [15, 86, 84], ⟨145, true, (82413/250000)⟩⟩, ⟨.polynomial 46, [85, 15, 78], ⟨158, true, (80851/250000)⟩⟩, ⟨.polynomial 47, [36, 30, 77], ⟨169, true, (161241/500000)⟩⟩, ⟨.polynomial 48, [80, 31, 16], ⟨189, true, (308757/1000000)⟩⟩, ⟨.polynomial 49, [128, 115, 126, 15, 74], ⟨13, true, (103139/1000000)⟩⟩, ⟨.polynomial 50, [48, 4, 11, 105, 47], ⟨245, true, (100869/500000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (100869/500000)⟩, ⟨13, true, (103139/1000000)⟩, ⟨189, true, (308757/1000000)⟩, ⟨169, true, (161241/500000)⟩, ⟨158, true, (80851/250000)⟩, ⟨145, true, (82413/250000)⟩, ⟨139, true, (357127/1000000)⟩, ⟨289, true, (368873/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨245, true, (100869/500000)⟩, ⟨13, true, (103139/1000000)⟩, ⟨189, true, (308757/1000000)⟩, ⟨169, true, (161241/500000)⟩, ⟨158, true, (80851/250000)⟩, ⟨145, true, (82413/250000)⟩, ⟨139, true, (357127/1000000)⟩, ⟨289, true, (368873/1000000)⟩, ⟨278, true, (32723/100000)⟩, ⟨128, true, (321961/1000000)⟩, ⟨249, true, (421717/1000000)⟩, ⟨247, true, (338363/1000000)⟩, ⟨124, true, (433021/1000000)⟩, ⟨69, true, (160129/500000)⟩, ⟨58, true, (355391/1000000)⟩, ⟨56, true, (20073/62500)⟩, ⟨45, true, (42591/125000)⟩, ⟨39, true, (359337/1000000)⟩, ⟨35, true, (53587/125000)⟩, ⟨457, true, (35913/250000)⟩, ⟨137, false, (75931/200000)⟩, ⟨357, true, (162359/1000000)⟩, ⟨347, true, (94153/500000)⟩, ⟨67, true, (67129/500000)⟩, ⟨378, true, (94411/1000000)⟩, ⟨37, true, (173337/1000000)⟩, ⟨146, false, (292061/500000)⟩, ⟨16, true, (96271/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨346, true, (61831/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨247, false, (117437/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨689, true, (182873/1000000)⟩, ⟨678, true, (14123/100000)⟩, ⟨469, true, (235717/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (124987/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 42, 44, 46, 47, 48, 49, 50, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 90, 92, 93, 94, 96, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120, 121, 122, 124, 126, 127, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [91, 2, 83, 9, 46], ⟨18, true, (25477/250000)⟩⟩, ⟨.polynomial 52, [2, 64, 85, 73, 21], ⟨14, true, (12923/100000)⟩⟩, ⟨.polynomial 53, [74, 32, 8, 65, 45], ⟨137, true, (147643/1000000)⟩⟩, ⟨.polynomial 7, [81, 28, 79, 92, 14, 91, 58], ⟨467, true, (81853/500000)⟩⟩, ⟨.polynomial 10, [16, 90, 67, 96, 15, 91, 55], ⟨127, true, (15703/125000)⟩⟩, ⟨.polynomial 54, [1, 90, 61, 21, 40, 91, 37], ⟨479, true, (115299/1000000)⟩⟩, ⟨.polynomial 55, [40, 91, 39, 92, 62, 20, 38], ⟨789, true, (2117/20000)⟩⟩, ⟨.polynomial 56, [47, 20, 77, 97, 17, 95, 56], ⟨46, true, (96049/500000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (96049/500000)⟩, ⟨789, true, (2117/20000)⟩, ⟨479, true, (115299/1000000)⟩, ⟨127, true, (15703/125000)⟩, ⟨467, true, (81853/500000)⟩, ⟨137, true, (147643/1000000)⟩, ⟨14, true, (12923/100000)⟩, ⟨18, true, (25477/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [26, 86, 23, 48, 96, 8, 62], ⟨356, true, (42967/200000)⟩⟩, ⟨.polynomial 58, [10, 87, 36, 49, 97, 21, 63], ⟨136, true, (13899/125000)⟩⟩, ⟨.polynomial 59, [98, 21, 33, 50, 35, 88, 64], ⟨367, true, (24651/200000)⟩⟩, ⟨.polynomial 60, [99, 21, 24, 51, 28, 89, 65], ⟨369, true, (14673/62500)⟩⟩, ⟨.polynomial 61, [30, 75, 33, 10, 98, 84, 56], ⟨37, true, (34859/200000)⟩⟩, ⟨.polynomial 16, [69, 18, 72, 49, 73, 76, 56], ⟨567, true, (54101/500000)⟩⟩, ⟨.polynomial 62, [54, 18, 26, 82, 95, 79, 53], ⟨258, true, (216987/1000000)⟩⟩, ⟨.polynomial 63, [13, 71, 78, 28, 99, 50, 43], ⟨47, true, (123853/1000000)⟩⟩]
def state11 : List Endpoint := [⟨47, true, (123853/1000000)⟩, ⟨258, true, (216987/1000000)⟩, ⟨567, true, (54101/500000)⟩, ⟨37, true, (34859/200000)⟩, ⟨369, true, (14673/62500)⟩, ⟨367, true, (24651/200000)⟩, ⟨136, true, (13899/125000)⟩, ⟨356, true, (42967/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [88, 72, 6, 10, 45, 46, 42], ⟨379, true, (115343/1000000)⟩⟩, ⟨.polynomial 65, [107, 9, 95], ⟨24, true, (189049/500000)⟩⟩, ⟨.polynomial 66, [5, 100, 1], ⟨39, true, (191319/500000)⟩⟩, ⟨.polynomial 67, [3, 105, 38], ⟨45, true, (72101/200000)⟩⟩, ⟨.polynomial 68, [4, 102, 14], ⟨49, true, (41519/125000)⟩⟩, ⟨.polynomial 69, [62, 103, 14], ⟨89, true, (323837/1000000)⟩⟩, ⟨.polynomial 70, [62, 60, 93], ⟨248, true, (123/1000)⟩⟩, ⟨.polynomial 71, [103, 99, 12], ⟨237, true, (61851/200000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (61851/200000)⟩, ⟨248, true, (123/1000)⟩, ⟨89, true, (323837/1000000)⟩, ⟨49, true, (41519/125000)⟩, ⟨45, true, (72101/200000)⟩, ⟨39, true, (191319/500000)⟩, ⟨24, true, (189049/500000)⟩, ⟨379, true, (115343/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [102, 100, 20], ⟨247, true, (174853/500000)⟩⟩, ⟨.polynomial 24, [22, 8, 55], ⟨139, true, (1203/3125)⟩⟩, ⟨.polynomial 72, [89, 20, 56], ⟨149, true, (330273/1000000)⟩⟩, ⟨.polynomial 73, [84, 57, 20], ⟨189, true, (40103/125000)⟩⟩, ⟨.polynomial 27, [36, 81], ⟨78, true, (35779/250000)⟩⟩, ⟨.polynomial 30, [34], ⟨134, false, (167587/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [85, 110, 118, 120, 10, 30, 103], ⟨456, true, (47787/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [86, 111, 119, 121, 29, 43, 103], ⟨146, true, (128879/500000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (128879/500000)⟩, ⟨456, true, (47787/250000)⟩, ⟨134, false, (167587/250000)⟩, ⟨78, true, (35779/250000)⟩, ⟨189, true, (40103/125000)⟩, ⟨149, true, (330273/1000000)⟩, ⟨139, true, (1203/3125)⟩, ⟨247, true, (174853/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [87, 112, 120, 122, 16, 7, 54], ⟨467, true, (93073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [88, 113, 121, 123, 12, 43, 103], ⟨469, true, (260443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [89, 114, 122, 124, 48, 19, 102], ⟨568, true, (43977/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [90, 115, 123, 125, 119, 30, 32], ⟨167, true, (4469/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [91, 116, 124, 126, 35, 45, 78], ⟨168, true, (73767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [92, 117, 125, 127, 8, 45, 61], ⟨678, true, (7741/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [93, 118, 126, 128, 16, 45, 104], ⟨689, true, (201729/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 25, 62, 125, 122, 100, 42], ⟨179, true, (32187/250000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (32187/250000)⟩, ⟨689, true, (201729/1000000)⟩, ⟨678, true, (7741/50000)⟩, ⟨168, true, (73767/500000)⟩, ⟨167, true, (4469/40000)⟩, ⟨568, true, (43977/250000)⟩, ⟨469, true, (260443/1000000)⟩, ⟨467, true, (93073/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨179, true, (32187/250000)⟩, ⟨689, true, (201729/1000000)⟩, ⟨678, true, (7741/50000)⟩, ⟨168, true, (73767/500000)⟩, ⟨167, true, (4469/40000)⟩, ⟨568, true, (43977/250000)⟩, ⟨469, true, (260443/1000000)⟩, ⟨467, true, (93073/500000)⟩, ⟨146, true, (128879/500000)⟩, ⟨456, true, (47787/250000)⟩, ⟨134, false, (167587/250000)⟩, ⟨78, true, (35779/250000)⟩, ⟨189, true, (40103/125000)⟩, ⟨149, true, (330273/1000000)⟩, ⟨139, true, (1203/3125)⟩, ⟨237, true, (61851/200000)⟩, ⟨248, true, (123/1000)⟩, ⟨45, true, (72101/200000)⟩, ⟨39, true, (191319/500000)⟩, ⟨24, true, (189049/500000)⟩, ⟨47, true, (123853/1000000)⟩, ⟨567, true, (54101/500000)⟩, ⟨369, true, (14673/62500)⟩, ⟨136, true, (13899/125000)⟩, ⟨356, true, (42967/200000)⟩, ⟨46, true, (96049/500000)⟩, ⟨479, true, (115299/1000000)⟩, ⟨14, true, (12923/100000)⟩, ⟨13, true, (103139/1000000)⟩, ⟨158, true, (80851/250000)⟩, ⟨145, true, (82413/250000)⟩, ⟨69, true, (160129/500000)⟩, ⟨67, true, (67129/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨247, false, (117437/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 24, 26, 28, 30, 31, 32, 34, 38, 41, 44, 45, 53, 63, 68, 71, 72, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 53, 76, 32, 17, 9, 60], ⟨457, true, (37357/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [45, 9, 74, 75, 39, 69], ⟨346, true, (3177/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 9, 74, 76, 87, 29, 80], ⟨16, true, (49369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [37, 10, 75, 77, 41, 18], ⟨236, true, (93169/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 62, 63, 3, 71, 68, 43], ⟨378, true, (23647/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 5, 31, 64, 88, 33, 23], ⟨37, true, (90711/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 6, 32, 65, 31, 3, 37], ⟨67, true, (155413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [47, 7, 33, 66, 75, 21], ⟨137, true, (31427/200000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (31427/200000)⟩, ⟨67, true, (155413/1000000)⟩, ⟨37, true, (90711/500000)⟩, ⟨378, true, (23647/250000)⟩, ⟨236, true, (93169/1000000)⟩, ⟨16, true, (49369/500000)⟩, ⟨346, true, (3177/25000)⟩, ⟨457, true, (37357/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [48, 8, 34, 67, 6, 31, 30], ⟨367, true, (16839/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [42, 62, 9, 13, 77, 7, 75], ⟨347, true, (190767/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [43, 63, 10, 14, 75, 34, 73], ⟨357, true, (5731/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [44, 64, 11, 15, 34, 53], ⟨137, false, (182397/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [45, 65, 12, 16, 26, 34], ⟨379, true, (12833/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [46, 66, 13, 17, 43, 22, 73], ⟨457, true, (32067/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, false⟩, [47, 67, 14, 18, 27, 20], ⟨479, true, (12487/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [48, 68, 15, 19, 44, 20, 70], ⟨578, true, (2428/15625)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (2428/15625)⟩, ⟨479, true, (12487/100000)⟩, ⟨457, true, (32067/200000)⟩, ⟨379, true, (12833/100000)⟩, ⟨137, false, (182397/500000)⟩, ⟨357, true, (5731/31250)⟩, ⟨347, true, (190767/1000000)⟩, ⟨367, true, (16839/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 8,9, false⟩, [49, 69, 16, 20, 28, 17], ⟨789, true, (108469/1000000)⟩⟩, ⟨.polynomial 74, [36, 62], ⟨25, true, (175937/1000000)⟩⟩, ⟨.polynomial 32, [12, 98, 7], ⟨35, true, (228907/500000)⟩⟩, ⟨.polynomial 33, [13, 95, 6], ⟨39, true, (6293/15625)⟩⟩, ⟨.polynomial 34, [40, 100, 6], ⟨45, true, (94297/250000)⟩⟩, ⟨.polynomial 35, [101, 14, 42], ⟨56, true, (71323/200000)⟩⟩, ⟨.polynomial 36, [102, 33, 6], ⟨58, true, (97877/250000)⟩⟩, ⟨.polynomial 37, [16, 99, 76], ⟨69, true, (341413/1000000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (341413/1000000)⟩, ⟨58, true, (97877/250000)⟩, ⟨56, true, (71323/200000)⟩, ⟨45, true, (94297/250000)⟩, ⟨39, true, (6293/15625)⟩, ⟨35, true, (228907/500000)⟩, ⟨25, true, (175937/1000000)⟩, ⟨789, true, (108469/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 75, [20, 97, 47], ⟨123, true, (297361/1000000)⟩⟩, ⟨.polynomial 76, [21, 97, 16], ⟨237, true, (320881/1000000)⟩⟩, ⟨.polynomial 38, [100, 99, 34], ⟨124, true, (221879/500000)⟩⟩, ⟨.polynomial 39, [101, 99, 34], ⟨247, true, (186073/500000)⟩⟩, ⟨.polynomial 40, [102, 98, 34], ⟨249, true, (446443/1000000)⟩⟩, ⟨.polynomial 41, [102, 100, 32], ⟨128, true, (166767/500000)⟩⟩, ⟨.polynomial 42, [102, 101, 32], ⟨278, true, (17041/50000)⟩⟩, ⟨.polynomial 43, [102, 101, 32], ⟨289, true, (387729/1000000)⟩⟩]
def state18 : List Endpoint := [⟨289, true, (387729/1000000)⟩, ⟨278, true, (17041/50000)⟩, ⟨128, true, (166767/500000)⟩, ⟨249, true, (446443/1000000)⟩, ⟨247, true, (186073/500000)⟩, ⟨124, true, (221879/500000)⟩, ⟨237, true, (320881/1000000)⟩, ⟨123, true, (297361/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [24, 19, 32], ⟨139, true, (414213/1000000)⟩⟩, ⟨.polynomial 45, [19, 92, 91], ⟨145, true, (69267/200000)⟩⟩, ⟨.polynomial 77, [93, 19, 34], ⟨149, true, (173309/500000)⟩⟩, ⟨.polynomial 46, [93, 19, 89], ⟨158, true, (21337/62500)⟩⟩, ⟨.polynomial 47, [40, 36, 89], ⟨169, true, (333473/1000000)⟩⟩, ⟨.polynomial 48, [91, 37, 20], ⟨189, true, (330217/1000000)⟩⟩, ⟨.polynomial 78, [76, 110, 12, 112, 72], ⟨236, true, (9501/100000)⟩⟩, ⟨.polynomial 2, [14, 106, 114, 107, 86], ⟨138, true, (50853/500000)⟩⟩]
def state19 : List Endpoint := [⟨138, true, (50853/500000)⟩, ⟨236, true, (9501/100000)⟩, ⟨189, true, (330217/1000000)⟩, ⟨169, true, (333473/1000000)⟩, ⟨158, true, (21337/62500)⟩, ⟨149, true, (173309/500000)⟩, ⟨145, true, (69267/200000)⟩, ⟨139, true, (414213/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨138, true, (50853/500000)⟩, ⟨236, true, (9501/100000)⟩, ⟨189, true, (330217/1000000)⟩, ⟨169, true, (333473/1000000)⟩, ⟨158, true, (21337/62500)⟩, ⟨149, true, (173309/500000)⟩, ⟨145, true, (69267/200000)⟩, ⟨139, true, (414213/1000000)⟩, ⟨289, true, (387729/1000000)⟩, ⟨278, true, (17041/50000)⟩, ⟨128, true, (166767/500000)⟩, ⟨249, true, (446443/1000000)⟩, ⟨247, true, (186073/500000)⟩, ⟨124, true, (221879/500000)⟩, ⟨123, true, (297361/1000000)⟩, ⟨69, true, (341413/1000000)⟩, ⟨58, true, (97877/250000)⟩, ⟨56, true, (71323/200000)⟩, ⟨45, true, (94297/250000)⟩, ⟨39, true, (6293/15625)⟩, ⟨35, true, (228907/500000)⟩, ⟨25, true, (175937/1000000)⟩, ⟨457, true, (32067/200000)⟩, ⟨137, false, (182397/500000)⟩, ⟨357, true, (5731/31250)⟩, ⟨347, true, (190767/1000000)⟩, ⟨67, true, (155413/1000000)⟩, ⟨37, true, (90711/500000)⟩, ⟨378, true, (23647/250000)⟩, ⟨16, true, (49369/500000)⟩, ⟨179, true, (32187/250000)⟩, ⟨689, true, (201729/1000000)⟩, ⟨678, true, (7741/50000)⟩, ⟨469, true, (260443/1000000)⟩, ⟨467, true, (93073/500000)⟩, ⟨134, false, (167587/250000)⟩, ⟨78, true, (35779/250000)⟩, ⟨248, true, (123/1000)⟩, ⟨24, true, (189049/500000)⟩, ⟨369, true, (14673/62500)⟩, ⟨136, true, (13899/125000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 28, 29, 30, 33, 34, 35, 37, 40, 41, 42, 46, 47, 50, 51, 56, 59, 62, 63, 73, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [38, 66, 18, 37, 50], ⟨48, true, (59099/500000)⟩⟩, ⟨.polynomial 50, [45, 7, 14, 73, 36], ⟨245, true, (225903/1000000)⟩⟩, ⟨.polynomial 80, [89, 9, 81, 16, 50], ⟨13, true, (114973/1000000)⟩⟩, ⟨.polynomial 51, [90, 5, 82, 13, 51], ⟨18, true, (21449/200000)⟩⟩, ⟨.polynomial 52, [1, 68, 84, 75, 27], ⟨14, true, (137511/1000000)⟩⟩, ⟨.polynomial 5, [76, 8, 45, 10, 52], ⟨146, true, (10439/40000)⟩⟩, ⟨.polynomial 53, [77, 36, 13, 70, 51], ⟨137, true, (161861/1000000)⟩⟩, ⟨.polynomial 81, [1, 37, 71, 10, 52], ⟨167, true, (1754/15625)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (1754/15625)⟩, ⟨137, true, (161861/1000000)⟩, ⟨146, true, (10439/40000)⟩, ⟨14, true, (137511/1000000)⟩, ⟨18, true, (21449/200000)⟩, ⟨13, true, (114973/1000000)⟩, ⟨245, true, (225903/1000000)⟩, ⟨48, true, (59099/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [77, 70, 15, 73, 53], ⟨359, true, (94857/1000000)⟩⟩, ⟨.polynomial 83, [16, 67, 48, 39, 50], ⟨379, true, (133617/1000000)⟩⟩, ⟨.polynomial 84, [75, 13, 43, 72, 55], ⟨569, true, (47981/500000)⟩⟩, ⟨.polynomial 10, [24, 93, 75, 32, 23, 94, 64], ⟨127, true, (66841/500000)⟩⟩, ⟨.polynomial 54, [46, 93, 70, 30, 45, 94, 54], ⟨479, true, (128327/1000000)⟩⟩, ⟨.polynomial 55, [45, 94, 44, 95, 71, 29, 55], ⟨789, true, (116531/1000000)⟩⟩, ⟨.polynomial 56, [58, 29, 83, 100, 25, 98, 65], ⟨46, true, (202991/1000000)⟩⟩, ⟨.polynomial 57, [35, 92, 32, 59, 99, 13, 71], ⟨356, true, (236349/1000000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (236349/1000000)⟩, ⟨46, true, (202991/1000000)⟩, ⟨789, true, (116531/1000000)⟩, ⟨479, true, (128327/1000000)⟩, ⟨127, true, (66841/500000)⟩, ⟨569, true, (47981/500000)⟩, ⟨379, true, (133617/1000000)⟩, ⟨359, true, (94857/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 58, [13, 93, 45, 60, 100, 29, 72], ⟨136, true, (115231/1000000)⟩⟩, ⟨.polynomial 59, [101, 29, 43, 61, 44, 94, 73], ⟨367, true, (34363/250000)⟩⟩, ⟨.polynomial 60, [102, 29, 33, 62, 37, 95, 74], ⟨369, true, (126253/500000)⟩⟩, ⟨.polynomial 61, [39, 83, 43, 14, 101, 90, 65], ⟨37, true, (186361/1000000)⟩⟩, ⟨.polynomial 85, [102, 25, 81, 15, 101, 84, 66], ⟨79, true, (93249/1000000)⟩⟩, ⟨.polynomial 16, [79, 27, 82, 15, 10, 85, 66], ⟨567, true, (113631/1000000)⟩⟩, ⟨.polynomial 62, [66, 26, 35, 90, 36, 88, 57], ⟨258, true, (122453/500000)⟩⟩, ⟨.polynomial 63, [18, 81, 87, 38, 103, 56, 64], ⟨47, true, (133643/1000000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (133643/1000000)⟩, ⟨258, true, (122453/500000)⟩, ⟨567, true, (113631/1000000)⟩, ⟨79, true, (93249/1000000)⟩, ⟨37, true, (186361/1000000)⟩, ⟨369, true, (126253/500000)⟩, ⟨367, true, (34363/250000)⟩, ⟨136, true, (115231/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [110, 108, 25], ⟨23, true, (28101/100000)⟩⟩, ⟨.polynomial 65, [111, 10, 102], ⟨24, true, (388991/1000000)⟩⟩, ⟨.polynomial 66, [6, 5, 16], ⟨39, true, (413227/1000000)⟩⟩, ⟨.polynomial 67, [3, 109, 49], ⟨45, true, (193489/500000)⟩⟩, ⟨.polynomial 68, [4, 7, 15], ⟨49, true, (355219/1000000)⟩⟩, ⟨.polynomial 18, [55, 8, 87], ⟨69, true, (170831/500000)⟩⟩, ⟨.polynomial 69, [66, 9, 16], ⟨89, true, (5514/15625)⟩⟩, ⟨.polynomial 71, [32, 106, 13], ⟨237, true, (162731/500000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (162731/500000)⟩, ⟨89, true, (5514/15625)⟩, ⟨69, true, (170831/500000)⟩, ⟨49, true, (355219/1000000)⟩, ⟨45, true, (193489/500000)⟩, ⟨39, true, (413227/1000000)⟩, ⟨24, true, (388991/1000000)⟩, ⟨23, true, (28101/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 87, [109, 108, 26], ⟨124, true, (17879/40000)⟩⟩, ⟨.polynomial 88, [57, 26, 96], ⟨135, true, (438253/1000000)⟩⟩, ⟨.polynomial 24, [27, 24, 64], ⟨139, true, (212113/500000)⟩⟩, ⟨.polynomial 72, [99, 22, 65], ⟨149, true, (14003/40000)⟩⟩, ⟨.polynomial 89, [28, 66, 94], ⟨169, true, (83501/250000)⟩⟩, ⟨.polynomial 25, [5, 94], ⟨37, true, (23447/125000)⟩⟩, ⟨.polynomial 27, [47, 93], ⟨78, true, (7453/50000)⟩⟩, ⟨.polynomial 29, [14], ⟨234, true, (28101/100000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (28101/100000)⟩, ⟨78, true, (7453/50000)⟩, ⟨37, true, (23447/125000)⟩, ⟨169, true, (83501/250000)⟩, ⟨149, true, (14003/40000)⟩, ⟨139, true, (212113/500000)⟩, ⟨135, true, (438253/1000000)⟩, ⟨124, true, (17879/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨234, true, (28101/100000)⟩, ⟨78, true, (7453/50000)⟩, ⟨37, true, (23447/125000)⟩, ⟨169, true, (83501/250000)⟩, ⟨149, true, (14003/40000)⟩, ⟨139, true, (212113/500000)⟩, ⟨135, true, (438253/1000000)⟩, ⟨124, true, (17879/40000)⟩, ⟨237, true, (162731/500000)⟩, ⟨89, true, (5514/15625)⟩, ⟨69, true, (170831/500000)⟩, ⟨49, true, (355219/1000000)⟩, ⟨45, true, (193489/500000)⟩, ⟨39, true, (413227/1000000)⟩, ⟨24, true, (388991/1000000)⟩, ⟨47, true, (133643/1000000)⟩, ⟨258, true, (122453/500000)⟩, ⟨567, true, (113631/1000000)⟩, ⟨79, true, (93249/1000000)⟩, ⟨369, true, (126253/500000)⟩, ⟨136, true, (115231/1000000)⟩, ⟨356, true, (236349/1000000)⟩, ⟨46, true, (202991/1000000)⟩, ⟨789, true, (116531/1000000)⟩, ⟨479, true, (128327/1000000)⟩, ⟨127, true, (66841/500000)⟩, ⟨359, true, (94857/1000000)⟩, ⟨137, true, (161861/1000000)⟩, ⟨14, true, (137511/1000000)⟩, ⟨18, true, (21449/200000)⟩, ⟨13, true, (114973/1000000)⟩, ⟨245, true, (225903/1000000)⟩, ⟨48, true, (59099/500000)⟩, ⟨138, true, (50853/500000)⟩, ⟨236, true, (9501/100000)⟩, ⟨158, true, (21337/62500)⟩, ⟨145, true, (69267/200000)⟩, ⟨289, true, (387729/1000000)⟩, ⟨278, true, (17041/50000)⟩, ⟨128, true, (166767/500000)⟩, ⟨249, true, (446443/1000000)⟩, ⟨247, true, (186073/500000)⟩, ⟨58, true, (97877/250000)⟩, ⟨457, true, (32067/200000)⟩, ⟨357, true, (5731/31250)⟩, ⟨347, true, (190767/1000000)⟩, ⟨67, true, (155413/1000000)⟩, ⟨378, true, (23647/250000)⟩, ⟨248, true, (123/1000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 31, 33, 35, 36, 37, 38, 39, 40, 41, 44, 46, 48, 49, 50, 51, 52, 56, 62, 64, 65, 66, 68, 77, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [36], ⟨134, false, (130733/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [64, 35, 91, 93, 13, 32, 79], ⟨456, true, (40647/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [65, 36, 92, 94, 30, 9, 79], ⟨146, true, (265479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [66, 37, 93, 95, 18, 44, 48], ⟨467, true, (98539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [67, 38, 94, 96, 15, 44, 79], ⟨469, true, (33943/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [68, 39, 95, 97, 47, 21, 79], ⟨568, true, (191033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [69, 40, 96, 98, 92, 31, 33], ⟨167, true, (23301/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [70, 41, 97, 99, 36, 46, 40], ⟨168, true, (30533/200000)⟩⟩]
def state25 : List Endpoint := [⟨168, true, (30533/200000)⟩, ⟨167, true, (23301/200000)⟩, ⟨568, true, (191033/1000000)⟩, ⟨469, true, (33943/125000)⟩, ⟨467, true, (98539/500000)⟩, ⟨146, true, (265479/1000000)⟩, ⟨456, true, (40647/200000)⟩, ⟨134, false, (130733/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [71, 42, 98, 100, 9, 46, 55], ⟨678, true, (31873/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [72, 43, 99, 101, 18, 46, 82], ⟨689, true, (6663/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [71, 54, 98, 12, 72, 10, 67], ⟨247, false, (146743/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [61, 28, 57, 99, 96, 79, 14], ⟨179, true, (130543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [68, 9, 94, 95, 12, 89], ⟨346, true, (130147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 9, 94, 96, 106, 41, 99], ⟨16, true, (25013/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 10, 95, 97, 14, 22], ⟨236, true, (96089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 84, 85, 58, 47, 57, 44], ⟨78, true, (2421/15625)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (2421/15625)⟩, ⟨236, true, (96089/1000000)⟩, ⟨16, true, (25013/250000)⟩, ⟨346, true, (130147/1000000)⟩, ⟨179, true, (130543/1000000)⟩, ⟨247, false, (146743/250000)⟩, ⟨689, true, (6663/31250)⟩, ⟨678, true, (31873/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [69, 85, 86, 59, 92, 90, 49], ⟨378, true, (3817/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [69, 5, 41, 87, 108, 47, 30], ⟨37, true, (12129/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 6, 42, 88, 40, 4, 28], ⟨67, true, (162437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [71, 7, 43, 89, 96, 24], ⟨137, true, (164803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [72, 8, 44, 90, 7, 40, 39], ⟨367, true, (70397/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [70, 85, 9, 14, 98, 8, 96], ⟨347, true, (19301/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [71, 86, 10, 15, 28, 43, 48], ⟨357, true, (192827/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [72, 87, 11, 16, 43, 77], ⟨137, false, (180487/500000)⟩⟩]
def state27 : List Endpoint := [⟨137, false, (180487/500000)⟩, ⟨357, true, (192827/1000000)⟩, ⟨347, true, (19301/100000)⟩, ⟨367, true, (70397/500000)⟩, ⟨137, true, (164803/1000000)⟩, ⟨67, true, (162437/1000000)⟩, ⟨37, true, (12129/62500)⟩, ⟨378, true, (3817/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨137, false, (180487/500000)⟩, ⟨357, true, (192827/1000000)⟩, ⟨347, true, (19301/100000)⟩, ⟨367, true, (70397/500000)⟩, ⟨137, true, (164803/1000000)⟩, ⟨67, true, (162437/1000000)⟩, ⟨37, true, (12129/62500)⟩, ⟨378, true, (3817/40000)⟩, ⟨78, true, (2421/15625)⟩, ⟨236, true, (96089/1000000)⟩, ⟨16, true, (25013/250000)⟩, ⟨179, true, (130543/1000000)⟩, ⟨247, false, (146743/250000)⟩, ⟨689, true, (6663/31250)⟩, ⟨678, true, (31873/200000)⟩, ⟨168, true, (30533/200000)⟩, ⟨167, true, (23301/200000)⟩, ⟨568, true, (191033/1000000)⟩, ⟨469, true, (33943/125000)⟩, ⟨467, true, (98539/500000)⟩, ⟨146, true, (265479/1000000)⟩, ⟨456, true, (40647/200000)⟩, ⟨134, false, (130733/200000)⟩, ⟨234, true, (28101/100000)⟩, ⟨149, true, (14003/40000)⟩, ⟨139, true, (212113/500000)⟩, ⟨24, true, (388991/1000000)⟩, ⟨47, true, (133643/1000000)⟩, ⟨567, true, (113631/1000000)⟩, ⟨79, true, (93249/1000000)⟩, ⟨369, true, (126253/500000)⟩, ⟨136, true, (115231/1000000)⟩, ⟨789, true, (116531/1000000)⟩, ⟨158, true, (21337/62500)⟩, ⟨145, true, (69267/200000)⟩, ⟨248, true, (123/1000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 38, 39, 41, 42, 43, 44, 47, 59, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [36, 51, 11, 16, 25, 30], ⟨379, true, (140747/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [37, 52, 12, 17, 35, 22, 59], ⟨457, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, false⟩, [38, 53, 13, 18, 26, 20], ⟨479, true, (66087/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [39, 54, 14, 19, 36, 20, 56], ⟨578, true, (162771/1000000)⟩⟩, ⟨.polynomial 74, [30, 48], ⟨25, true, (90503/500000)⟩⟩, ⟨.polynomial 32, [11, 80, 6], ⟨35, true, (479891/1000000)⟩⟩, ⟨.polynomial 33, [12, 35, 5], ⟨39, true, (21403/50000)⟩⟩, ⟨.polynomial 34, [34, 82, 5], ⟨45, true, (393403/1000000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (393403/1000000)⟩, ⟨39, true, (21403/50000)⟩, ⟨35, true, (479891/1000000)⟩, ⟨25, true, (90503/500000)⟩, ⟨578, true, (162771/1000000)⟩, ⟨479, true, (66087/500000)⟩, ⟨457, true, (4169/25000)⟩, ⟨379, true, (140747/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [83, 13, 36], ⟨56, true, (92267/250000)⟩⟩, ⟨.polynomial 36, [84, 17, 5], ⟨58, true, (82143/200000)⟩⟩, ⟨.polynomial 37, [15, 39, 61], ⟨69, true, (174343/500000)⟩⟩, ⟨.polynomial 75, [20, 80, 42], ⟨123, true, (951/3125)⟩⟩, ⟨.polynomial 76, [21, 80, 15], ⟨237, true, (329883/1000000)⟩⟩, ⟨.polynomial 38, [83, 82, 33], ⟨124, true, (451479/1000000)⟩⟩, ⟨.polynomial 39, [84, 82, 33], ⟨247, true, (191539/500000)⟩⟩, ⟨.polynomial 40, [85, 81, 33], ⟨249, true, (57193/125000)⟩⟩]
def state29 : List Endpoint := [⟨249, true, (57193/125000)⟩, ⟨247, true, (191539/500000)⟩, ⟨124, true, (451479/1000000)⟩, ⟨237, true, (329883/1000000)⟩, ⟨123, true, (951/3125)⟩, ⟨69, true, (174343/500000)⟩, ⟨58, true, (82143/200000)⟩, ⟨56, true, (92267/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [85, 83, 31], ⟨128, true, (67733/200000)⟩⟩, ⟨.polynomial 42, [85, 84, 31], ⟨278, true, (69073/200000)⟩⟩, ⟨.polynomial 43, [85, 84, 31], ⟨289, true, (24951/62500)⟩⟩, ⟨.polynomial 44, [23, 18, 30], ⟨139, true, (436093/1000000)⟩⟩, ⟨.polynomial 45, [18, 77, 76], ⟨145, true, (8819/25000)⟩⟩, ⟨.polynomial 77, [78, 18, 32], ⟨149, true, (355717/1000000)⟩⟩, ⟨.polynomial 46, [78, 18, 74], ⟨158, true, (348771/1000000)⟩⟩, ⟨.polynomial 47, [39, 34, 74], ⟨169, true, (21253/62500)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (21253/62500)⟩, ⟨158, true, (348771/1000000)⟩, ⟨149, true, (355717/1000000)⟩, ⟨145, true, (8819/25000)⟩, ⟨139, true, (436093/1000000)⟩, ⟨289, true, (24951/62500)⟩, ⟨278, true, (69073/200000)⟩, ⟨128, true, (67733/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [76, 35, 56], ⟨189, true, (170037/500000)⟩⟩, ⟨.polynomial 78, [48, 93, 12, 95, 37], ⟨236, true, (9679/100000)⟩⟩, ⟨.polynomial 2, [14, 89, 97, 90, 72], ⟨138, true, (102687/1000000)⟩⟩, ⟨.polynomial 79, [53, 86, 19, 62, 71], ⟨48, true, (122557/1000000)⟩⟩, ⟨.polynomial 50, [51, 7, 14, 93, 50], ⟨245, true, (47391/200000)⟩⟩, ⟨.polynomial 80, [109, 9, 101, 17, 71], ⟨13, true, (7477/62500)⟩⟩, ⟨.polynomial 51, [110, 5, 102, 13, 72], ⟨18, true, (109667/1000000)⟩⟩, ⟨.polynomial 52, [1, 88, 104, 95, 31], ⟨14, true, (140167/1000000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (140167/1000000)⟩, ⟨18, true, (109667/1000000)⟩, ⟨13, true, (7477/62500)⟩, ⟨245, true, (47391/200000)⟩, ⟨48, true, (122557/1000000)⟩, ⟨138, true, (102687/1000000)⟩, ⟨236, true, (9679/100000)⟩, ⟨189, true, (170037/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 5, [96, 8, 63, 10, 73], ⟨146, true, (33571/125000)⟩⟩, ⟨.polynomial 53, [97, 44, 13, 90, 72], ⟨137, true, (521/3125)⟩⟩, ⟨.polynomial 82, [96, 89, 14, 92, 73], ⟨359, true, (12299/125000)⟩⟩, ⟨.polynomial 83, [15, 86, 65, 46, 71], ⟨379, true, (35723/250000)⟩⟩, ⟨.polynomial 84, [94, 12, 54, 91, 75], ⟨569, true, (49409/500000)⟩⟩, ⟨.polynomial 10, [23, 112, 94, 32, 22, 113, 84], ⟨127, true, (1711/12500)⟩⟩, ⟨.polynomial 54, [57, 112, 89, 30, 56, 113, 75], ⟨479, true, (26857/200000)⟩⟩, ⟨.polynomial 55, [53, 113, 52, 114, 90, 29, 76], ⟨789, true, (6101/50000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (6101/50000)⟩, ⟨479, true, (26857/200000)⟩, ⟨127, true, (1711/12500)⟩, ⟨569, true, (49409/500000)⟩, ⟨379, true, (35723/250000)⟩, ⟨359, true, (12299/125000)⟩, ⟨137, true, (521/3125)⟩, ⟨146, true, (33571/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨789, true, (6101/50000)⟩, ⟨479, true, (26857/200000)⟩, ⟨127, true, (1711/12500)⟩, ⟨569, true, (49409/500000)⟩, ⟨379, true, (35723/250000)⟩, ⟨359, true, (12299/125000)⟩, ⟨137, true, (521/3125)⟩, ⟨146, true, (33571/125000)⟩, ⟨14, true, (140167/1000000)⟩, ⟨18, true, (109667/1000000)⟩, ⟨13, true, (7477/62500)⟩, ⟨245, true, (47391/200000)⟩, ⟨48, true, (122557/1000000)⟩, ⟨138, true, (102687/1000000)⟩, ⟨236, true, (9679/100000)⟩, ⟨169, true, (21253/62500)⟩, ⟨158, true, (348771/1000000)⟩, ⟨149, true, (355717/1000000)⟩, ⟨145, true, (8819/25000)⟩, ⟨289, true, (24951/62500)⟩, ⟨278, true, (69073/200000)⟩, ⟨128, true, (67733/200000)⟩, ⟨249, true, (57193/125000)⟩, ⟨247, true, (191539/500000)⟩, ⟨124, true, (451479/1000000)⟩, ⟨123, true, (951/3125)⟩, ⟨69, true, (174343/500000)⟩, ⟨58, true, (82143/200000)⟩, ⟨56, true, (92267/250000)⟩, ⟨39, true, (21403/50000)⟩, ⟨35, true, (479891/1000000)⟩, ⟨457, true, (4169/25000)⟩, ⟨357, true, (192827/1000000)⟩, ⟨347, true, (19301/100000)⟩, ⟨67, true, (162437/1000000)⟩, ⟨37, true, (12129/62500)⟩, ⟨378, true, (3817/40000)⟩, ⟨78, true, (2421/15625)⟩, ⟨16, true, (25013/250000)⟩, ⟨179, true, (130543/1000000)⟩, ⟨469, true, (33943/125000)⟩, ⟨134, false, (130733/200000)⟩, ⟨234, true, (28101/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 38, 41, 42, 45, 46, 47, 48, 50, 51, 58, 62, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [42, 26, 69, 86, 22, 84, 52], ⟨46, true, (207987/1000000)⟩⟩, ⟨.polynomial 57, [31, 78, 29, 43, 85, 12, 57], ⟨356, true, (9877/40000)⟩⟩, ⟨.polynomial 58, [12, 79, 40, 44, 86, 26, 58], ⟨136, true, (117723/1000000)⟩⟩, ⟨.polynomial 59, [87, 26, 37, 45, 38, 80, 59], ⟨367, true, (71971/500000)⟩⟩, ⟨.polynomial 60, [88, 26, 30, 46, 33, 81, 60], ⟨369, true, (26137/100000)⟩⟩, ⟨.polynomial 85, [87, 22, 66, 13, 86, 69, 52], ⟨79, true, (95149/1000000)⟩⟩, ⟨.polynomial 16, [64, 24, 67, 13, 9, 70, 52], ⟨567, true, (58179/500000)⟩⟩, ⟨.polynomial 62, [49, 23, 31, 75, 32, 73, 48], ⟨258, true, (257467/1000000)⟩⟩]
def state33 : List Endpoint := [⟨258, true, (257467/1000000)⟩, ⟨567, true, (58179/500000)⟩, ⟨79, true, (95149/1000000)⟩, ⟨369, true, (26137/100000)⟩, ⟨367, true, (71971/500000)⟩, ⟨136, true, (117723/1000000)⟩, ⟨356, true, (9877/40000)⟩, ⟨46, true, (207987/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 63, [16, 66, 72, 34, 88, 48, 51], ⟨47, true, (27489/200000)⟩⟩, ⟨.polynomial 86, [95, 93, 23], ⟨23, true, (28279/100000)⟩⟩, ⟨.polynomial 65, [96, 9, 87], ⟨24, true, (393987/1000000)⟩⟩, ⟨.polynomial 66, [46, 5, 15], ⟨39, true, (86421/200000)⟩⟩, ⟨.polynomial 67, [3, 94, 43], ⟨45, true, (79441/200000)⟩⟩, ⟨.polynomial 68, [4, 7, 14], ⟨49, true, (366879/1000000)⟩⟩, ⟨.polynomial 18, [48, 8, 72], ⟨69, true, (175293/500000)⟩⟩, ⟨.polynomial 69, [52, 9, 15], ⟨89, true, (372113/1000000)⟩⟩]
def state34 : List Endpoint := [⟨89, true, (372113/1000000)⟩, ⟨69, true, (175293/500000)⟩, ⟨49, true, (366879/1000000)⟩, ⟨45, true, (79441/200000)⟩, ⟨39, true, (86421/200000)⟩, ⟨24, true, (393987/1000000)⟩, ⟨23, true, (28279/100000)⟩, ⟨47, true, (27489/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 70, [58, 61, 86], ⟨248, true, (12501/100000)⟩⟩, ⟨.polynomial 71, [31, 92, 13], ⟨237, true, (83433/250000)⟩⟩, ⟨.polynomial 90, [32, 70, 13], ⟨269, false, (394829/1000000)⟩⟩, ⟨.polynomial 87, [96, 95, 26], ⟨124, true, (56821/125000)⟩⟩, ⟨.polynomial 88, [52, 26, 83], ⟨135, true, (452547/1000000)⟩⟩, ⟨.polynomial 24, [27, 25, 60], ⟨139, true, (88031/200000)⟩⟩, ⟨.polynomial 72, [86, 23, 61], ⟨149, true, (89457/250000)⟩⟩, ⟨.polynomial 91, [38, 4], ⟨129, true, (41761/200000)⟩⟩]
def state35 : List Endpoint := [⟨129, true, (41761/200000)⟩, ⟨149, true, (89457/250000)⟩, ⟨139, true, (88031/200000)⟩, ⟨135, true, (452547/1000000)⟩, ⟨124, true, (56821/125000)⟩, ⟨269, false, (394829/1000000)⟩, ⟨237, true, (83433/250000)⟩, ⟨248, true, (12501/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 29, [14], ⟨234, true, (28279/100000)⟩⟩, ⟨.polynomial 30, [43], ⟨134, false, (16181/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [83, 40, 110, 112, 13, 37, 98], ⟨456, true, (208973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [84, 41, 111, 113, 35, 7, 98], ⟨146, true, (2149/8000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [85, 42, 112, 114, 19, 51, 61], ⟨467, true, (8083/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [86, 43, 113, 115, 15, 51, 98], ⟨469, true, (277279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [87, 44, 114, 116, 57, 22, 98], ⟨568, true, (49811/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [88, 45, 115, 117, 111, 33, 37], ⟨167, true, (59117/500000)⟩⟩]
def state36 : List Endpoint := [⟨167, true, (59117/500000)⟩, ⟨568, true, (49811/250000)⟩, ⟨469, true, (277279/1000000)⟩, ⟨467, true, (8083/40000)⟩, ⟨146, true, (2149/8000)⟩, ⟨456, true, (208973/1000000)⟩, ⟨134, false, (16181/25000)⟩, ⟨234, true, (28279/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [89, 46, 116, 118, 41, 53, 45], ⟨168, true, (154881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [90, 47, 117, 119, 70, 53, 69], ⟨678, true, (40587/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [91, 48, 118, 120, 18, 53, 101], ⟨689, true, (2763/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [90, 67, 117, 70, 91, 10, 86], ⟨247, false, (586783/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [80, 29, 70, 118, 115, 98, 51], ⟨179, true, (32871/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [87, 9, 113, 114, 12, 108], ⟨346, true, (131701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 9, 113, 115, 125, 46, 118], ⟨16, true, (4019/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 10, 114, 116, 14, 21], ⟨236, true, (97713/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (97713/1000000)⟩, ⟨16, true, (4019/40000)⟩, ⟨346, true, (131701/1000000)⟩, ⟨179, true, (32871/250000)⟩, ⟨247, false, (586783/1000000)⟩, ⟨689, true, (2763/12500)⟩, ⟨678, true, (40587/250000)⟩, ⟨168, true, (154881/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨236, true, (97713/1000000)⟩, ⟨16, true, (4019/40000)⟩, ⟨346, true, (131701/1000000)⟩, ⟨179, true, (32871/250000)⟩, ⟨247, false, (586783/1000000)⟩, ⟨689, true, (2763/12500)⟩, ⟨678, true, (40587/250000)⟩, ⟨168, true, (154881/1000000)⟩, ⟨167, true, (59117/500000)⟩, ⟨568, true, (49811/250000)⟩, ⟨469, true, (277279/1000000)⟩, ⟨467, true, (8083/40000)⟩, ⟨146, true, (2149/8000)⟩, ⟨456, true, (208973/1000000)⟩, ⟨134, false, (16181/25000)⟩, ⟨234, true, (28279/100000)⟩, ⟨129, true, (41761/200000)⟩, ⟨149, true, (89457/250000)⟩, ⟨139, true, (88031/200000)⟩, ⟨135, true, (452547/1000000)⟩, ⟨124, true, (56821/125000)⟩, ⟨248, true, (12501/100000)⟩, ⟨69, true, (175293/500000)⟩, ⟨39, true, (86421/200000)⟩, ⟨24, true, (393987/1000000)⟩, ⟨47, true, (27489/200000)⟩, ⟨567, true, (58179/500000)⟩, ⟨79, true, (95149/1000000)⟩, ⟨369, true, (26137/100000)⟩, ⟨136, true, (117723/1000000)⟩, ⟨356, true, (9877/40000)⟩, ⟨46, true, (207987/1000000)⟩, ⟨789, true, (6101/50000)⟩, ⟨479, true, (26857/200000)⟩, ⟨127, true, (1711/12500)⟩, ⟨359, true, (12299/125000)⟩, ⟨18, true, (109667/1000000)⟩, ⟨13, true, (7477/62500)⟩, ⟨48, true, (122557/1000000)⟩, ⟨138, true, (102687/1000000)⟩, ⟨158, true, (348771/1000000)⟩, ⟨145, true, (8819/25000)⟩, ⟨58, true, (82143/200000)⟩, ⟨457, true, (4169/25000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 29, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 45, 49, 50, 52, 53, 56, 58, 67, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [4, 11, 76, 77, 20, 34], ⟨126, true, (93739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 65, 66, 44, 39, 43, 37], ⟨78, true, (160391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [50, 66, 67, 45, 73, 71, 41], ⟨378, true, (47903/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 6, 36, 68, 88, 40, 26], ⟨37, true, (200179/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 7, 37, 69, 35, 5, 26], ⟨67, true, (82723/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [52, 8, 38, 70, 25, 21], ⟨127, true, (137577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [53, 9, 39, 71, 78, 24], ⟨137, true, (168071/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [54, 10, 40, 72, 9, 36, 35], ⟨367, true, (1153/8000)⟩⟩]
def state38 : List Endpoint := [⟨367, true, (1153/8000)⟩, ⟨137, true, (168071/1000000)⟩, ⟨127, true, (137577/1000000)⟩, ⟨67, true, (82723/500000)⟩, ⟨37, true, (200179/1000000)⟩, ⟨378, true, (47903/500000)⟩, ⟨78, true, (160391/1000000)⟩, ⟨126, true, (93739/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [52, 67, 11, 16, 80, 10, 78], ⟨347, true, (19407/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [53, 68, 12, 17, 28, 39, 44], ⟨357, true, (50091/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [54, 69, 13, 18, 39, 59], ⟨137, false, (71773/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [55, 70, 14, 19, 29, 39], ⟨379, true, (146353/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [56, 71, 15, 20, 53, 25, 78], ⟨457, true, (169589/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, false⟩, [57, 72, 16, 21, 30, 23], ⟨479, true, (67769/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [58, 73, 17, 22, 54, 23, 75], ⟨578, true, (83191/500000)⟩⟩, ⟨.polynomial 74, [39, 67], ⟨25, true, (18333/100000)⟩⟩]
def state39 : List Endpoint := [⟨25, true, (18333/100000)⟩, ⟨578, true, (83191/500000)⟩, ⟨479, true, (67769/500000)⟩, ⟨457, true, (169589/1000000)⟩, ⟨379, true, (146353/1000000)⟩, ⟨137, false, (71773/200000)⟩, ⟨357, true, (50091/250000)⟩, ⟨347, true, (19407/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [12, 98, 6], ⟨35, true, (493543/1000000)⟩⟩, ⟨.polynomial 33, [13, 44, 5], ⟨39, true, (441681/1000000)⟩⟩, ⟨.polynomial 34, [43, 100, 5], ⟨45, true, (200017/500000)⟩⟩, ⟨.polynomial 35, [101, 14, 45], ⟨56, true, (93701/250000)⟩⟩, ⟨.polynomial 36, [102, 18, 5], ⟨58, true, (419773/1000000)⟩⟩, ⟨.polynomial 37, [16, 48, 80], ⟨69, true, (70719/200000)⟩⟩, ⟨.polynomial 75, [22, 21, 51], ⟨123, true, (12367/40000)⟩⟩, ⟨.polynomial 76, [23, 99, 15], ⟨237, true, (167419/500000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (167419/500000)⟩, ⟨123, true, (12367/40000)⟩, ⟨69, true, (70719/200000)⟩, ⟨58, true, (419773/1000000)⟩, ⟨56, true, (93701/250000)⟩, ⟨45, true, (200017/500000)⟩, ⟨39, true, (441681/1000000)⟩, ⟨35, true, (493543/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [101, 23, 36], ⟨124, true, (113841/250000)⟩⟩, ⟨.polynomial 39, [102, 101, 36], ⟨247, true, (15523/40000)⟩⟩, ⟨.polynomial 40, [103, 100, 36], ⟨249, true, (463279/1000000)⟩⟩, ⟨.polynomial 41, [26, 102, 34], ⟨128, true, (17081/50000)⟩⟩, ⟨.polynomial 42, [104, 103, 34], ⟨278, true, (87087/250000)⟩⟩, ⟨.polynomial 43, [104, 103, 34], ⟨289, true, (1272/3125)⟩⟩, ⟨.polynomial 44, [23, 18, 33], ⟨139, true, (111477/250000)⟩⟩, ⟨.polynomial 45, [18, 96, 95], ⟨145, true, (355589/1000000)⟩⟩]
def state41 : List Endpoint := [⟨145, true, (355589/1000000)⟩, ⟨139, true, (111477/250000)⟩, ⟨289, true, (1272/3125)⟩, ⟨278, true, (87087/250000)⟩, ⟨128, true, (17081/50000)⟩, ⟨249, true, (463279/1000000)⟩, ⟨247, true, (15523/40000)⟩, ⟨124, true, (113841/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨145, true, (355589/1000000)⟩, ⟨139, true, (111477/250000)⟩, ⟨289, true, (1272/3125)⟩, ⟨278, true, (87087/250000)⟩, ⟨128, true, (17081/50000)⟩, ⟨249, true, (463279/1000000)⟩, ⟨247, true, (15523/40000)⟩, ⟨124, true, (113841/250000)⟩, ⟨237, true, (167419/500000)⟩, ⟨123, true, (12367/40000)⟩, ⟨69, true, (70719/200000)⟩, ⟨58, true, (419773/1000000)⟩, ⟨56, true, (93701/250000)⟩, ⟨45, true, (200017/500000)⟩, ⟨39, true, (441681/1000000)⟩, ⟨35, true, (493543/1000000)⟩, ⟨25, true, (18333/100000)⟩, ⟨578, true, (83191/500000)⟩, ⟨479, true, (67769/500000)⟩, ⟨457, true, (169589/1000000)⟩, ⟨137, false, (71773/200000)⟩, ⟨357, true, (50091/250000)⟩, ⟨347, true, (19407/100000)⟩, ⟨127, true, (137577/1000000)⟩, ⟨67, true, (82723/500000)⟩, ⟨37, true, (200179/1000000)⟩, ⟨378, true, (47903/500000)⟩, ⟨78, true, (160391/1000000)⟩, ⟨16, true, (4019/40000)⟩, ⟨179, true, (32871/250000)⟩, ⟨247, false, (586783/1000000)⟩, ⟨689, true, (2763/12500)⟩, ⟨678, true, (40587/250000)⟩, ⟨168, true, (154881/1000000)⟩, ⟨167, true, (59117/500000)⟩, ⟨469, true, (277279/1000000)⟩, ⟨467, true, (8083/40000)⟩, ⟨134, false, (16181/25000)⟩, ⟨234, true, (28279/100000)⟩, ⟨248, true, (12501/100000)⟩, ⟨24, true, (393987/1000000)⟩, ⟨369, true, (26137/100000)⟩, ⟨136, true, (117723/1000000)⟩, ⟨789, true, (6101/50000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 28, 29, 30, 33, 35, 36, 37, 38, 39, 40, 42, 43, 46, 47, 53, 56, 60, 61, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 77, [65, 18, 29], ⟨149, true, (180011/500000)⟩⟩, ⟨.polynomial 46, [65, 18, 61], ⟨158, true, (176191/500000)⟩⟩, ⟨.polynomial 47, [36, 31, 61], ⟨169, true, (171359/500000)⟩⟩, ⟨.polynomial 48, [63, 32, 46], ⟨189, true, (43313/125000)⟩⟩, ⟨.polynomial 78, [42, 80, 12, 81, 34], ⟨236, true, (3059/31250)⟩⟩, ⟨.polynomial 92, [12, 81, 82, 28, 35], ⟨126, true, (3759/40000)⟩⟩, ⟨.polynomial 2, [15, 77, 84, 78, 60], ⟨138, true, (103371/1000000)⟩⟩, ⟨.polynomial 79, [47, 74, 20, 46, 59], ⟨48, true, (62789/500000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (62789/500000)⟩, ⟨138, true, (103371/1000000)⟩, ⟨126, true, (3759/40000)⟩, ⟨236, true, (3059/31250)⟩, ⟨189, true, (43313/125000)⟩, ⟨169, true, (171359/500000)⟩, ⟨158, true, (176191/500000)⟩, ⟨149, true, (180011/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [46, 8, 15, 81, 45], ⟨245, true, (48451/200000)⟩⟩, ⟨.polynomial 80, [96, 10, 88, 18, 59], ⟨13, true, (122003/1000000)⟩⟩, ⟨.polynomial 51, [97, 6, 89, 14, 60], ⟨18, true, (6949/62500)⟩⟩, ⟨.polynomial 52, [1, 76, 91, 83, 31], ⟨14, true, (28321/200000)⟩⟩, ⟨.polynomial 5, [84, 9, 54, 11, 61], ⟨146, true, (272229/1000000)⟩⟩, ⟨.polynomial 53, [85, 42, 14, 78, 60], ⟨137, true, (169/1000)⟩⟩, ⟨.polynomial 82, [84, 77, 15, 80, 61], ⟨359, true, (49989/500000)⟩⟩, ⟨.polynomial 83, [16, 74, 56, 44, 59], ⟨379, true, (147393/1000000)⟩⟩]
def state43 : List Endpoint := [⟨379, true, (147393/1000000)⟩, ⟨359, true, (49989/500000)⟩, ⟨137, true, (169/1000)⟩, ⟨146, true, (272229/1000000)⟩, ⟨14, true, (28321/200000)⟩, ⟨18, true, (6949/62500)⟩, ⟨13, true, (122003/1000000)⟩, ⟨245, true, (48451/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 84, [82, 13, 51, 79, 63], ⟨569, true, (6261/62500)⟩⟩, ⟨.polynomial 10, [24, 99, 82, 33, 23, 100, 72], ⟨127, true, (13839/100000)⟩⟩, ⟨.polynomial 54, [54, 99, 77, 31, 53, 100, 63], ⟨479, true, (13699/100000)⟩⟩, ⟨.polynomial 55, [51, 100, 50, 101, 78, 30, 64], ⟨789, true, (25023/200000)⟩⟩, ⟨.polynomial 56, [58, 30, 90, 106, 25, 104, 73], ⟨46, true, (211363/1000000)⟩⟩, ⟨.polynomial 57, [36, 98, 33, 59, 105, 12, 78], ⟨356, true, (126391/500000)⟩⟩, ⟨.polynomial 58, [12, 99, 50, 60, 106, 29, 79], ⟨136, true, (118997/1000000)⟩⟩, ⟨.polynomial 59, [107, 29, 47, 61, 48, 100, 80], ⟨367, true, (36773/250000)⟩⟩]
def state44 : List Endpoint := [⟨367, true, (36773/250000)⟩, ⟨136, true, (118997/1000000)⟩, ⟨356, true, (126391/500000)⟩, ⟨46, true, (211363/1000000)⟩, ⟨789, true, (25023/200000)⟩, ⟨479, true, (13699/100000)⟩, ⟨127, true, (13839/100000)⟩, ⟨569, true, (6261/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [108, 29, 34, 62, 38, 101, 81], ⟨369, true, (26689/100000)⟩⟩, ⟨.polynomial 85, [107, 24, 87, 13, 106, 90, 73], ⟨79, true, (96077/1000000)⟩⟩, ⟨.polynomial 16, [85, 26, 88, 13, 9, 91, 73], ⟨567, true, (58813/500000)⟩⟩, ⟨.polynomial 62, [65, 25, 34, 96, 36, 94, 64], ⟨258, true, (52763/200000)⟩⟩, ⟨.polynomial 63, [16, 87, 93, 38, 108, 63, 72], ⟨47, true, (139629/1000000)⟩⟩, ⟨.polynomial 86, [115, 113, 24], ⟨23, true, (17743/62500)⟩⟩, ⟨.polynomial 65, [116, 9, 107], ⟨24, true, (397363/1000000)⟩⟩, ⟨.polynomial 66, [56, 5, 15], ⟨39, true, (443649/1000000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (443649/1000000)⟩, ⟨24, true, (397363/1000000)⟩, ⟨23, true, (17743/62500)⟩, ⟨47, true, (139629/1000000)⟩, ⟨258, true, (52763/200000)⟩, ⟨567, true, (58813/500000)⟩, ⟨79, true, (96077/1000000)⟩, ⟨369, true, (26689/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨39, true, (443649/1000000)⟩, ⟨24, true, (397363/1000000)⟩, ⟨23, true, (17743/62500)⟩, ⟨47, true, (139629/1000000)⟩, ⟨258, true, (52763/200000)⟩, ⟨567, true, (58813/500000)⟩, ⟨79, true, (96077/1000000)⟩, ⟨369, true, (26689/100000)⟩, ⟨367, true, (36773/250000)⟩, ⟨136, true, (118997/1000000)⟩, ⟨356, true, (126391/500000)⟩, ⟨46, true, (211363/1000000)⟩, ⟨789, true, (25023/200000)⟩, ⟨479, true, (13699/100000)⟩, ⟨127, true, (13839/100000)⟩, ⟨379, true, (147393/1000000)⟩, ⟨359, true, (49989/500000)⟩, ⟨137, true, (169/1000)⟩, ⟨146, true, (272229/1000000)⟩, ⟨14, true, (28321/200000)⟩, ⟨18, true, (6949/62500)⟩, ⟨13, true, (122003/1000000)⟩, ⟨245, true, (48451/200000)⟩, ⟨48, true, (62789/500000)⟩, ⟨138, true, (103371/1000000)⟩, ⟨126, true, (3759/40000)⟩, ⟨236, true, (3059/31250)⟩, ⟨169, true, (171359/500000)⟩, ⟨158, true, (176191/500000)⟩, ⟨145, true, (355589/1000000)⟩, ⟨289, true, (1272/3125)⟩, ⟨278, true, (87087/250000)⟩, ⟨249, true, (463279/1000000)⟩, ⟨247, true, (15523/40000)⟩, ⟨58, true, (419773/1000000)⟩, ⟨457, true, (169589/1000000)⟩, ⟨357, true, (50091/250000)⟩, ⟨347, true, (19407/100000)⟩, ⟨67, true, (82723/500000)⟩, ⟨37, true, (200179/1000000)⟩, ⟨378, true, (47903/500000)⟩, ⟨78, true, (160391/1000000)⟩, ⟨179, true, (32871/250000)⟩, ⟨168, true, (154881/1000000)⟩, ⟨234, true, (28279/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 34, 35, 37, 38, 43, 51, 53, 54, 56, 57, 58, 59, 61, 65, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 67, [3, 82, 35], ⟨45, true, (201109/500000)⟩⟩, ⟨.polynomial 68, [4, 7, 14], ⟨49, true, (46587/125000)⟩⟩, ⟨.polynomial 18, [40, 8, 61], ⟨69, true, (354523/1000000)⟩⟩, ⟨.polynomial 69, [44, 9, 15], ⟨89, true, (381583/1000000)⟩⟩, ⟨.polynomial 70, [48, 51, 75], ⟨248, true, (12679/100000)⟩⟩, ⟨.polynomial 71, [31, 81, 13], ⟨237, true, (16899/50000)⟩⟩, ⟨.polynomial 90, [32, 60, 13], ⟨269, false, (388211/1000000)⟩⟩, ⟨.polynomial 87, [84, 32, 25], ⟨124, true, (114801/250000)⟩⟩]
def state46 : List Endpoint := [⟨124, true, (114801/250000)⟩, ⟨269, false, (388211/1000000)⟩, ⟨237, true, (16899/50000)⟩, ⟨248, true, (12679/100000)⟩, ⟨89, true, (381583/1000000)⟩, ⟨69, true, (354523/1000000)⟩, ⟨49, true, (46587/125000)⟩, ⟨45, true, (201109/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 21, [33, 83, 51], ⟨128, true, (10683/31250)⟩⟩, ⟨.polynomial 88, [45, 26, 73], ⟨135, true, (115591/250000)⟩⟩, ⟨.polynomial 24, [27, 25, 52], ⟨139, true, (447877/1000000)⟩⟩, ⟨.polynomial 72, [76, 24, 53], ⟨149, true, (180737/500000)⟩⟩, ⟨.polynomial 91, [39, 5], ⟨129, true, (106331/500000)⟩⟩, ⟨.polynomial 29, [15], ⟨234, true, (17743/62500)⟩⟩, ⟨.polynomial 30, [43], ⟨134, false, (644411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [73, 41, 98, 100, 14, 37, 88], ⟨456, true, (6623/31250)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (6623/31250)⟩, ⟨134, false, (644411/1000000)⟩, ⟨234, true, (17743/62500)⟩, ⟨129, true, (106331/500000)⟩, ⟨149, true, (180737/500000)⟩, ⟨139, true, (447877/1000000)⟩, ⟨135, true, (115591/250000)⟩, ⟨128, true, (10683/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [74, 42, 99, 101, 19, 49, 53], ⟨467, true, (102311/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [75, 43, 100, 102, 15, 49, 87], ⟨469, true, (56063/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [76, 44, 101, 103, 52, 22, 87], ⟨568, true, (203457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [77, 45, 102, 104, 99, 33, 36], ⟨167, true, (119047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [78, 46, 103, 105, 40, 11, 44], ⟨168, true, (156309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [79, 47, 104, 106, 62, 52, 61], ⟨678, true, (164583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [80, 48, 105, 107, 18, 52, 90], ⟨689, true, (45113/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [79, 59, 105, 62, 80, 9, 76], ⟨247, false, (586667/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, false, (586667/1000000)⟩, ⟨689, true, (45113/200000)⟩, ⟨678, true, (164583/1000000)⟩, ⟨168, true, (156309/1000000)⟩, ⟨167, true, (119047/1000000)⟩, ⟨568, true, (203457/1000000)⟩, ⟨469, true, (56063/200000)⟩, ⟨467, true, (102311/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [70, 29, 62, 106, 103, 87, 51], ⟨179, true, (1319/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 43, 50, 102, 11, 97], ⟨346, true, (26641/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 9, 102, 103, 112, 45, 106], ⟨16, true, (3147/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 10, 103, 104, 13, 21], ⟨236, true, (4929/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [4, 11, 104, 105, 20, 42], ⟨126, true, (23683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [78, 93, 94, 64, 52, 63, 49], ⟨78, true, (16337/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [79, 94, 95, 65, 101, 99, 54], ⟨378, true, (19211/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [79, 6, 44, 96, 115, 52, 31], ⟨37, true, (3181/15625)⟩⟩]
def state49 : List Endpoint := [⟨37, true, (3181/15625)⟩, ⟨378, true, (19211/200000)⟩, ⟨78, true, (16337/100000)⟩, ⟨126, true, (23683/250000)⟩, ⟨236, true, (4929/50000)⟩, ⟨16, true, (3147/31250)⟩, ⟨346, true, (26641/200000)⟩, ⟨179, true, (1319/10000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨37, true, (3181/15625)⟩, ⟨378, true, (19211/200000)⟩, ⟨78, true, (16337/100000)⟩, ⟨126, true, (23683/250000)⟩, ⟨236, true, (4929/50000)⟩, ⟨16, true, (3147/31250)⟩, ⟨346, true, (26641/200000)⟩, ⟨179, true, (1319/10000)⟩, ⟨247, false, (586667/1000000)⟩, ⟨689, true, (45113/200000)⟩, ⟨678, true, (164583/1000000)⟩, ⟨168, true, (156309/1000000)⟩, ⟨167, true, (119047/1000000)⟩, ⟨568, true, (203457/1000000)⟩, ⟨469, true, (56063/200000)⟩, ⟨467, true, (102311/500000)⟩, ⟨456, true, (6623/31250)⟩, ⟨134, false, (644411/1000000)⟩, ⟨234, true, (17743/62500)⟩, ⟨129, true, (106331/500000)⟩, ⟨149, true, (180737/500000)⟩, ⟨139, true, (447877/1000000)⟩, ⟨135, true, (115591/250000)⟩, ⟨124, true, (114801/250000)⟩, ⟨248, true, (12679/100000)⟩, ⟨69, true, (354523/1000000)⟩, ⟨24, true, (397363/1000000)⟩, ⟨47, true, (139629/1000000)⟩, ⟨567, true, (58813/500000)⟩, ⟨79, true, (96077/1000000)⟩, ⟨369, true, (26689/100000)⟩, ⟨367, true, (36773/250000)⟩, ⟨136, true, (118997/1000000)⟩, ⟨356, true, (126391/500000)⟩, ⟨46, true, (211363/1000000)⟩, ⟨789, true, (25023/200000)⟩, ⟨479, true, (13699/100000)⟩, ⟨359, true, (49989/500000)⟩, ⟨146, true, (272229/1000000)⟩, ⟨158, true, (176191/500000)⟩, ⟨145, true, (355589/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 50, 60, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 7, 36, 61, 34, 5, 25], ⟨67, true, (167073/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [45, 8, 37, 62, 24, 20], ⟨127, true, (139591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [46, 9, 38, 63, 70, 23], ⟨137, true, (1357/8000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [44, 58, 10, 15, 71, 9, 69], ⟨347, true, (195019/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [45, 59, 11, 16, 26, 37, 41], ⟨357, true, (204653/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [46, 60, 12, 17, 37, 51], ⟨137, false, (71577/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [47, 61, 13, 18, 27, 36], ⟨379, true, (239/1600)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [48, 62, 14, 19, 47, 23, 69], ⟨457, true, (85477/500000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (85477/500000)⟩, ⟨379, true, (239/1600)⟩, ⟨137, false, (71577/200000)⟩, ⟨357, true, (204653/1000000)⟩, ⟨347, true, (195019/1000000)⟩, ⟨137, true, (1357/8000)⟩, ⟨127, true, (139591/1000000)⟩, ⟨67, true, (167073/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, false⟩, [49, 63, 15, 20, 28, 22], ⟨479, true, (137199/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [50, 64, 16, 21, 48, 22, 66], ⟨578, true, (168201/1000000)⟩⟩, ⟨.polynomial 32, [10, 88, 5], ⟨35, true, (501237/1000000)⟩⟩, ⟨.polynomial 33, [11, 40, 4], ⟨39, true, (112259/250000)⟩⟩, ⟨.polynomial 34, [39, 90, 4], ⟨45, true, (403583/1000000)⟩⟩, ⟨.polynomial 35, [91, 12, 41], ⟨56, true, (377699/1000000)⟩⟩, ⟨.polynomial 36, [92, 16, 4], ⟨58, true, (424571/1000000)⟩⟩, ⟨.polynomial 37, [14, 44, 70], ⟨69, true, (7123/20000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (7123/20000)⟩, ⟨58, true, (424571/1000000)⟩, ⟨56, true, (377699/1000000)⟩, ⟨45, true, (403583/1000000)⟩, ⟨39, true, (112259/250000)⟩, ⟨35, true, (501237/1000000)⟩, ⟨578, true, (168201/1000000)⟩, ⟨479, true, (137199/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [20, 19, 48], ⟨123, true, (312309/1000000)⟩⟩, ⟨.polynomial 76, [21, 89, 48], ⟨237, true, (21167/62500)⟩⟩, ⟨.polynomial 38, [91, 21, 56], ⟨124, true, (459961/1000000)⟩⟩, ⟨.polynomial 39, [92, 91, 34], ⟨247, true, (195311/500000)⟩⟩, ⟨.polynomial 40, [93, 90, 34], ⟨249, true, (93263/200000)⟩⟩, ⟨.polynomial 41, [24, 92, 32], ⟨128, true, (344041/1000000)⟩⟩, ⟨.polynomial 42, [94, 93, 32], ⟨278, true, (350583/1000000)⟩⟩, ⟨.polynomial 43, [94, 93, 32], ⟨289, true, (82313/200000)⟩⟩]
def state52 : List Endpoint := [⟨289, true, (82313/200000)⟩, ⟨278, true, (350583/1000000)⟩, ⟨128, true, (344041/1000000)⟩, ⟨249, true, (93263/200000)⟩, ⟨247, true, (195311/500000)⟩, ⟨124, true, (459961/1000000)⟩, ⟨237, true, (21167/62500)⟩, ⟨123, true, (312309/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [21, 17, 31], ⟨139, true, (4509/10000)⟩⟩, ⟨.polynomial 45, [17, 86, 85], ⟨145, true, (178477/500000)⟩⟩, ⟨.polynomial 77, [87, 17, 33], ⟨149, true, (362099/1000000)⟩⟩, ⟨.polynomial 46, [87, 17, 83], ⟨158, true, (354201/1000000)⟩⟩, ⟨.polynomial 47, [40, 35, 83], ⟨169, true, (343947/1000000)⟩⟩, ⟨.polynomial 48, [85, 36, 64], ⟨189, true, (70003/200000)⟩⟩, ⟨.polynomial 78, [48, 102, 12, 103, 38], ⟨236, true, (98689/1000000)⟩⟩, ⟨.polynomial 92, [12, 103, 104, 29, 39], ⟨126, true, (47521/500000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (47521/500000)⟩, ⟨236, true, (98689/1000000)⟩, ⟨189, true, (70003/200000)⟩, ⟨169, true, (343947/1000000)⟩, ⟨158, true, (354201/1000000)⟩, ⟨149, true, (362099/1000000)⟩, ⟨145, true, (178477/500000)⟩, ⟨139, true, (4509/10000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [15, 99, 106, 100, 83], ⟨138, true, (103813/1000000)⟩⟩, ⟨.polynomial 79, [59, 96, 20, 57, 82], ⟨48, true, (127717/1000000)⟩⟩, ⟨.polynomial 50, [52, 8, 15, 103, 51], ⟨245, true, (122703/500000)⟩⟩, ⟨.polynomial 80, [117, 10, 110, 18, 82], ⟨13, true, (24663/200000)⟩⟩, ⟨.polynomial 51, [118, 6, 111, 14, 83], ⟨18, true, (56071/500000)⟩⟩, ⟨.polynomial 52, [1, 98, 113, 105, 31], ⟨14, true, (142333/1000000)⟩⟩, ⟨.polynomial 93, [19, 45, 57, 99, 82], ⟨127, true, (27953/200000)⟩⟩, ⟨.polynomial 5, [107, 10, 71, 12, 85], ⟨146, true, (34251/125000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (34251/125000)⟩, ⟨127, true, (27953/200000)⟩, ⟨14, true, (142333/1000000)⟩, ⟨18, true, (56071/500000)⟩, ⟨13, true, (24663/200000)⟩, ⟨245, true, (122703/500000)⟩, ⟨48, true, (127717/1000000)⟩, ⟨138, true, (103813/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨146, true, (34251/125000)⟩, ⟨127, true, (27953/200000)⟩, ⟨14, true, (142333/1000000)⟩, ⟨18, true, (56071/500000)⟩, ⟨13, true, (24663/200000)⟩, ⟨245, true, (122703/500000)⟩, ⟨48, true, (127717/1000000)⟩, ⟨138, true, (103813/1000000)⟩, ⟨126, true, (47521/500000)⟩, ⟨236, true, (98689/1000000)⟩, ⟨169, true, (343947/1000000)⟩, ⟨158, true, (354201/1000000)⟩, ⟨149, true, (362099/1000000)⟩, ⟨145, true, (178477/500000)⟩, ⟨139, true, (4509/10000)⟩, ⟨289, true, (82313/200000)⟩, ⟨278, true, (350583/1000000)⟩, ⟨249, true, (93263/200000)⟩, ⟨247, true, (195311/500000)⟩, ⟨124, true, (459961/1000000)⟩, ⟨123, true, (312309/1000000)⟩, ⟨69, true, (7123/20000)⟩, ⟨58, true, (424571/1000000)⟩, ⟨56, true, (377699/1000000)⟩, ⟨45, true, (403583/1000000)⟩, ⟨39, true, (112259/250000)⟩, ⟨35, true, (501237/1000000)⟩, ⟨457, true, (85477/500000)⟩, ⟨357, true, (204653/1000000)⟩, ⟨347, true, (195019/1000000)⟩, ⟨67, true, (167073/1000000)⟩, ⟨37, true, (3181/15625)⟩, ⟨378, true, (19211/200000)⟩, ⟨78, true, (16337/100000)⟩, ⟨16, true, (3147/31250)⟩, ⟨179, true, (1319/10000)⟩, ⟨689, true, (45113/200000)⟩, ⟨678, true, (164583/1000000)⟩, ⟨168, true, (156309/1000000)⟩, ⟨469, true, (56063/200000)⟩, ⟨467, true, (102311/500000)⟩, ⟨134, false, (644411/1000000)⟩, ⟨234, true, (17743/62500)⟩, ⟨369, true, (26689/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 35, 36, 39, 40, 41, 42, 45, 47, 49, 50, 51, 54, 55, 57, 58, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [71, 35, 14, 64, 47], ⟨137, true, (170113/1000000)⟩⟩, ⟨.polynomial 82, [70, 63, 15, 66, 48], ⟨359, true, (20157/200000)⟩⟩, ⟨.polynomial 83, [16, 60, 45, 37, 46], ⟨379, true, (74961/500000)⟩⟩, ⟨.polynomial 84, [68, 13, 42, 65, 50], ⟨569, true, (20173/200000)⟩⟩, ⟨.polynomial 54, [44, 84, 62, 28, 43, 85, 49], ⟨479, true, (34603/250000)⟩⟩, ⟨.polynomial 55, [42, 85, 41, 86, 63, 27, 50], ⟨789, true, (31729/250000)⟩⟩, ⟨.polynomial 56, [48, 27, 75, 90, 23, 88, 59], ⟨46, true, (213217/1000000)⟩⟩, ⟨.polynomial 57, [33, 83, 30, 49, 89, 12, 63], ⟨356, true, (256031/1000000)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (256031/1000000)⟩, ⟨46, true, (213217/1000000)⟩, ⟨789, true, (31729/250000)⟩, ⟨479, true, (34603/250000)⟩, ⟨569, true, (20173/200000)⟩, ⟨379, true, (74961/500000)⟩, ⟨359, true, (20157/200000)⟩, ⟨137, true, (170113/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [12, 84, 42, 50, 90, 27, 64], ⟨136, true, (7503/62500)⟩⟩, ⟨.polynomial 59, [91, 27, 39, 51, 40, 85, 65], ⟨367, true, (148827/1000000)⟩⟩, ⟨.polynomial 60, [92, 27, 31, 52, 35, 86, 66], ⟨369, true, (16869/62500)⟩⟩, ⟨.polynomial 85, [92, 23, 72, 13, 91, 75, 59], ⟨79, true, (9653/100000)⟩⟩, ⟨.polynomial 16, [70, 25, 73, 12, 8, 76, 59], ⟨567, true, (23649/200000)⟩⟩, ⟨.polynomial 62, [55, 24, 32, 81, 33, 79, 54], ⟨258, true, (267491/1000000)⟩⟩, ⟨.polynomial 63, [16, 72, 78, 35, 93, 53, 58], ⟨47, true, (140771/1000000)⟩⟩, ⟨.polynomial 86, [99, 97, 24], ⟨23, true, (284689/1000000)⟩⟩]
def state56 : List Endpoint := [⟨23, true, (284689/1000000)⟩, ⟨47, true, (140771/1000000)⟩, ⟨258, true, (267491/1000000)⟩, ⟨567, true, (23649/200000)⟩, ⟨79, true, (9653/100000)⟩, ⟨369, true, (16869/62500)⟩, ⟨367, true, (148827/1000000)⟩, ⟨136, true, (7503/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 65, [100, 9, 92], ⟨24, true, (399217/1000000)⟩⟩, ⟨.polynomial 66, [48, 5, 14], ⟨39, true, (112509/250000)⟩⟩, ⟨.polynomial 67, [3, 99, 45], ⟨45, true, (16189/40000)⟩⟩, ⟨.polynomial 68, [4, 7, 14], ⟨49, true, (375713/1000000)⟩⟩, ⟨.polynomial 18, [50, 8, 78], ⟨69, true, (356603/1000000)⟩⟩, ⟨.polynomial 69, [54, 9, 15], ⟨89, true, (6044/15625)⟩⟩, ⟨.polynomial 70, [64, 68, 92], ⟨248, true, (7993/62500)⟩⟩, ⟨.polynomial 71, [32, 98, 13], ⟨237, true, (85129/250000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (85129/250000)⟩, ⟨248, true, (7993/62500)⟩, ⟨89, true, (6044/15625)⟩, ⟨69, true, (356603/1000000)⟩, ⟨49, true, (375713/1000000)⟩, ⟨45, true, (16189/40000)⟩, ⟨39, true, (112509/250000)⟩, ⟨24, true, (399217/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 90, [33, 77, 13], ⟨269, false, (96099/250000)⟩⟩, ⟨.polynomial 87, [101, 33, 25], ⟨124, true, (9241/20000)⟩⟩, ⟨.polynomial 21, [34, 100, 64], ⟨128, true, (344351/1000000)⟩⟩, ⟨.polynomial 88, [55, 26, 90], ⟨135, true, (233883/500000)⟩⟩, ⟨.polynomial 24, [27, 25, 63], ⟨139, true, (90387/200000)⟩⟩, ⟨.polynomial 91, [39, 4], ⟨129, true, (214707/1000000)⟩⟩, ⟨.polynomial 29, [14], ⟨234, true, (284689/1000000)⟩⟩, ⟨.polynomial 30, [44], ⟨134, false, (321523/500000)⟩⟩]
def state58 : List Endpoint := [⟨134, false, (321523/500000)⟩, ⟨234, true, (284689/1000000)⟩, ⟨129, true, (214707/1000000)⟩, ⟨139, true, (90387/200000)⟩, ⟨135, true, (233883/500000)⟩, ⟨128, true, (344351/1000000)⟩, ⟨124, true, (9241/20000)⟩, ⟨269, false, (96099/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [89, 41, 114, 116, 13, 37, 104], ⟨456, true, (106849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [90, 42, 115, 117, 18, 51, 62], ⟨467, true, (25753/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [91, 43, 116, 118, 14, 51, 103], ⟨469, true, (282023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [92, 44, 117, 119, 57, 21, 103], ⟨568, true, (102971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [93, 45, 118, 120, 115, 37, 35], ⟨167, true, (119581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [94, 46, 119, 121, 40, 10, 44], ⟨168, true, (39331/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [95, 47, 120, 122, 71, 54, 70], ⟨678, true, (165999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [96, 48, 121, 123, 17, 54, 106], ⟨689, true, (11413/50000)⟩⟩]
def state59 : List Endpoint := [⟨689, true, (11413/50000)⟩, ⟨678, true, (165999/1000000)⟩, ⟨168, true, (39331/250000)⟩, ⟨167, true, (119581/1000000)⟩, ⟨568, true, (102971/500000)⟩, ⟨469, true, (282023/1000000)⟩, ⟨467, true, (25753/125000)⟩, ⟨456, true, (106849/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨689, true, (11413/50000)⟩, ⟨678, true, (165999/1000000)⟩, ⟨168, true, (39331/250000)⟩, ⟨167, true, (119581/1000000)⟩, ⟨568, true, (102971/500000)⟩, ⟨469, true, (282023/1000000)⟩, ⟨467, true, (25753/125000)⟩, ⟨456, true, (106849/500000)⟩, ⟨134, false, (321523/500000)⟩, ⟨234, true, (284689/1000000)⟩, ⟨129, true, (214707/1000000)⟩, ⟨139, true, (90387/200000)⟩, ⟨135, true, (233883/500000)⟩, ⟨124, true, (9241/20000)⟩, ⟨237, true, (85129/250000)⟩, ⟨248, true, (7993/62500)⟩, ⟨69, true, (356603/1000000)⟩, ⟨39, true, (112509/250000)⟩, ⟨24, true, (399217/1000000)⟩, ⟨47, true, (140771/1000000)⟩, ⟨567, true, (23649/200000)⟩, ⟨79, true, (9653/100000)⟩, ⟨369, true, (16869/62500)⟩, ⟨367, true, (148827/1000000)⟩, ⟨136, true, (7503/62500)⟩, ⟨356, true, (256031/1000000)⟩, ⟨46, true, (213217/1000000)⟩, ⟨789, true, (31729/250000)⟩, ⟨479, true, (34603/250000)⟩, ⟨359, true, (20157/200000)⟩, ⟨146, true, (34251/125000)⟩, ⟨127, true, (27953/200000)⟩, ⟨14, true, (142333/1000000)⟩, ⟨18, true, (56071/500000)⟩, ⟨13, true, (24663/200000)⟩, ⟨48, true, (127717/1000000)⟩, ⟨138, true, (103813/1000000)⟩, ⟨126, true, (47521/500000)⟩, ⟨169, true, (343947/1000000)⟩, ⟨158, true, (354201/1000000)⟩, ⟨145, true, (178477/500000)⟩, ⟨58, true, (424571/1000000)⟩, ⟨457, true, (85477/500000)⟩, ⟨357, true, (204653/1000000)⟩, ⟨67, true, (167073/1000000)⟩, ⟨37, true, (3181/15625)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 53, 62, 67, 68, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [57, 43, 82, 45, 58, 9, 54], ⟨247, false, (293291/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [48, 21, 45, 83, 80, 65, 39], ⟨179, true, (33023/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 32, 39, 79, 11, 74], ⟨346, true, (134031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 9, 79, 80, 89, 35, 83], ⟨16, true, (100821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 10, 80, 81, 13, 18], ⟨236, true, (99123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [4, 11, 81, 82, 18, 36], ⟨126, true, (19083/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 71, 72, 48, 41, 47, 39], ⟨78, true, (165139/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [57, 72, 73, 49, 78, 76, 43], ⟨378, true, (96211/1000000)⟩⟩]
def state60 : List Endpoint := [⟨378, true, (96211/1000000)⟩, ⟨78, true, (165139/1000000)⟩, ⟨126, true, (19083/200000)⟩, ⟨236, true, (99123/1000000)⟩, ⟨16, true, (100821/1000000)⟩, ⟨346, true, (134031/1000000)⟩, ⟨179, true, (33023/250000)⟩, ⟨247, false, (293291/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [57, 6, 36, 74, 92, 42, 25], ⟨37, true, (102729/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [58, 7, 37, 75, 35, 5, 25], ⟨67, true, (167943/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [59, 8, 38, 76, 23, 20], ⟨127, true, (17591/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [60, 9, 39, 77, 83, 22], ⟨137, true, (85211/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [58, 72, 10, 15, 84, 9, 82], ⟨347, true, (39109/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [59, 73, 11, 16, 25, 38, 42], ⟨357, true, (8279/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [60, 74, 12, 17, 38, 65], ⟨137, false, (357313/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [61, 75, 13, 18, 26, 37], ⟨379, true, (75491/500000)⟩⟩]
def state61 : List Endpoint := [⟨379, true, (75491/500000)⟩, ⟨137, false, (357313/1000000)⟩, ⟨357, true, (8279/40000)⟩, ⟨347, true, (39109/200000)⟩, ⟨137, true, (85211/500000)⟩, ⟨127, true, (17591/125000)⟩, ⟨67, true, (167943/1000000)⟩, ⟨37, true, (102729/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [62, 76, 14, 19, 56, 23, 83], ⟨457, true, (85849/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [63, 77, 15, 20, 56, 21, 79], ⟨578, true, (169209/1000000)⟩⟩, ⟨.polynomial 32, [9, 100, 4], ⟨35, true, (505433/1000000)⟩⟩, ⟨.polynomial 33, [10, 40, 3], ⟨39, true, (45297/100000)⟩⟩, ⟨.polynomial 34, [39, 102, 3], ⟨45, true, (405469/1000000)⟩⟩, ⟨.polynomial 35, [103, 11, 41], ⟨56, true, (94797/250000)⟩⟩, ⟨.polynomial 36, [104, 15, 4], ⟨58, true, (106837/250000)⟩⟩, ⟨.polynomial 37, [13, 44, 83], ⟨69, true, (357473/1000000)⟩⟩]
def state62 : List Endpoint := [⟨69, true, (357473/1000000)⟩, ⟨58, true, (106837/250000)⟩, ⟨56, true, (94797/250000)⟩, ⟨45, true, (405469/1000000)⟩, ⟨39, true, (45297/100000)⟩, ⟨35, true, (505433/1000000)⟩, ⟨578, true, (169209/1000000)⟩, ⟨457, true, (85849/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 75, [19, 18, 48], ⟨123, true, (157293/500000)⟩⟩, ⟨.polynomial 76, [20, 101, 48], ⟨237, true, (6819/20000)⟩⟩, ⟨.polynomial 38, [103, 20, 56], ⟨124, true, (462423/1000000)⟩⟩, ⟨.polynomial 39, [104, 103, 33], ⟨247, true, (49003/125000)⟩⟩, ⟨.polynomial 40, [105, 102, 33], ⟨249, true, (468023/1000000)⟩⟩, ⟨.polynomial 41, [23, 104, 31], ⟨128, true, (345739/1000000)⟩⟩, ⟨.polynomial 42, [106, 105, 31], ⟨278, true, (351999/1000000)⟩⟩, ⟨.polynomial 43, [106, 105, 31], ⟨289, true, (20713/50000)⟩⟩]
def state63 : List Endpoint := [⟨289, true, (20713/50000)⟩, ⟨278, true, (351999/1000000)⟩, ⟨128, true, (345739/1000000)⟩, ⟨249, true, (468023/1000000)⟩, ⟨247, true, (49003/125000)⟩, ⟨124, true, (462423/1000000)⟩, ⟨237, true, (6819/20000)⟩, ⟨123, true, (157293/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨289, true, (20713/50000)⟩, ⟨278, true, (351999/1000000)⟩, ⟨128, true, (345739/1000000)⟩, ⟨249, true, (468023/1000000)⟩, ⟨247, true, (49003/125000)⟩, ⟨124, true, (462423/1000000)⟩, ⟨237, true, (6819/20000)⟩, ⟨123, true, (157293/500000)⟩, ⟨69, true, (357473/1000000)⟩, ⟨58, true, (106837/250000)⟩, ⟨56, true, (94797/250000)⟩, ⟨45, true, (405469/1000000)⟩, ⟨39, true, (45297/100000)⟩, ⟨35, true, (505433/1000000)⟩, ⟨578, true, (169209/1000000)⟩, ⟨457, true, (85849/500000)⟩, ⟨379, true, (75491/500000)⟩, ⟨137, false, (357313/1000000)⟩, ⟨357, true, (8279/40000)⟩, ⟨347, true, (39109/200000)⟩, ⟨137, true, (85211/500000)⟩, ⟨127, true, (17591/125000)⟩, ⟨67, true, (167943/1000000)⟩, ⟨37, true, (102729/500000)⟩, ⟨378, true, (96211/1000000)⟩, ⟨78, true, (165139/1000000)⟩, ⟨16, true, (100821/1000000)⟩, ⟨179, true, (33023/250000)⟩, ⟨247, false, (293291/500000)⟩, ⟨689, true, (11413/50000)⟩, ⟨678, true, (165999/1000000)⟩, ⟨168, true, (39331/250000)⟩, ⟨167, true, (119581/1000000)⟩, ⟨469, true, (282023/1000000)⟩, ⟨467, true, (25753/125000)⟩, ⟨134, false, (321523/500000)⟩, ⟨234, true, (284689/1000000)⟩, ⟨129, true, (214707/1000000)⟩, ⟨248, true, (7993/62500)⟩, ⟨24, true, (399217/1000000)⟩, ⟨369, true, (16869/62500)⟩, ⟨136, true, (7503/62500)⟩, ⟨789, true, (31729/250000)⟩, ⟨479, true, (34603/250000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42, 47, 50, 54, 56, 59, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [20, 16, 27], ⟨139, true, (56687/125000)⟩⟩, ⟨.polynomial 45, [16, 65, 64], ⟨145, true, (178849/500000)⟩⟩, ⟨.polynomial 77, [66, 45, 29], ⟨149, true, (22719/62500)⟩⟩, ⟨.polynomial 46, [66, 17, 62], ⟨158, true, (355209/1000000)⟩⟩, ⟨.polynomial 47, [36, 31, 62], ⟨169, true, (344673/1000000)⟩⟩, ⟨.polynomial 48, [64, 32, 47], ⟨189, true, (44001/125000)⟩⟩, ⟨.polynomial 78, [42, 80, 12, 81, 34], ⟨236, true, (12399/125000)⟩⟩, ⟨.polynomial 92, [12, 81, 82, 28, 35], ⟨126, true, (47813/500000)⟩⟩]
def state64 : List Endpoint := [⟨126, true, (47813/500000)⟩, ⟨236, true, (12399/125000)⟩, ⟨189, true, (44001/125000)⟩, ⟨169, true, (344673/1000000)⟩, ⟨158, true, (355209/1000000)⟩, ⟨149, true, (22719/62500)⟩, ⟨145, true, (178849/500000)⟩, ⟨139, true, (56687/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 2, [15, 77, 84, 78, 62], ⟨138, true, (52067/500000)⟩⟩, ⟨.polynomial 94, [78, 8, 77, 0, 44], ⟨389, true, (4679/50000)⟩⟩, ⟨.polynomial 79, [49, 76, 21, 48, 62], ⟨48, true, (128959/1000000)⟩⟩, ⟨.polynomial 50, [47, 9, 16, 82, 46], ⟨245, true, (123587/500000)⟩⟩, ⟨.polynomial 80, [96, 11, 89, 19, 62], ⟨13, true, (124103/1000000)⟩⟩, ⟨.polynomial 51, [97, 7, 90, 15, 63], ⟨18, true, (56369/500000)⟩⟩, ⟨.polynomial 52, [1, 78, 92, 84, 31], ⟨14, true, (71383/500000)⟩⟩, ⟨.polynomial 93, [20, 42, 52, 79, 62], ⟨127, true, (70407/500000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (70407/500000)⟩, ⟨14, true, (71383/500000)⟩, ⟨18, true, (56369/500000)⟩, ⟨13, true, (124103/1000000)⟩, ⟨245, true, (123587/500000)⟩, ⟨48, true, (128959/1000000)⟩, ⟨389, true, (4679/50000)⟩, ⟨138, true, (52067/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 5, [86, 11, 57, 13, 65], ⟨146, true, (275251/1000000)⟩⟩, ⟨.polynomial 53, [87, 44, 16, 81, 64], ⟨137, true, (85337/500000)⟩⟩, ⟨.polynomial 82, [86, 80, 17, 83, 65], ⟨359, true, (25301/250000)⟩⟩, ⟨.polynomial 83, [18, 77, 59, 46, 63], ⟨379, true, (4727/31250)⟩⟩, ⟨.polynomial 84, [85, 15, 53, 82, 67], ⟨569, true, (50629/500000)⟩⟩, ⟨.polynomial 54, [55, 100, 79, 32, 54, 101, 66], ⟨479, true, (13919/100000)⟩⟩, ⟨.polynomial 55, [52, 101, 51, 102, 80, 31, 67], ⟨789, true, (127989/1000000)⟩⟩, ⟨.polynomial 56, [59, 31, 91, 106, 26, 104, 76], ⟨46, true, (214307/1000000)⟩⟩]
def state66 : List Endpoint := [⟨46, true, (214307/1000000)⟩, ⟨789, true, (127989/1000000)⟩, ⟨479, true, (13919/100000)⟩, ⟨569, true, (50629/500000)⟩, ⟨379, true, (4727/31250)⟩, ⟨359, true, (25301/250000)⟩, ⟨137, true, (85337/500000)⟩, ⟨146, true, (275251/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [37, 99, 34, 60, 105, 12, 80], ⟨356, true, (8059/31250)⟩⟩, ⟨.polynomial 58, [12, 100, 51, 61, 106, 30, 81], ⟨136, true, (120651/1000000)⟩⟩, ⟨.polynomial 59, [107, 30, 48, 62, 49, 101, 82], ⟨367, true, (74911/500000)⟩⟩, ⟨.polynomial 60, [108, 30, 35, 63, 39, 102, 83], ⟨369, true, (33953/125000)⟩⟩, ⟨.polynomial 85, [108, 25, 89, 13, 107, 92, 76], ⟨79, true, (96827/1000000)⟩⟩, ⟨.polynomial 16, [87, 27, 90, 12, 8, 93, 76], ⟨567, true, (118629/1000000)⟩⟩, ⟨.polynomial 62, [66, 26, 35, 97, 37, 96, 65], ⟨258, true, (4213/15625)⟩⟩, ⟨.polynomial 63, [16, 89, 95, 39, 109, 64, 75], ⟨47, true, (141397/1000000)⟩⟩]
def state67 : List Endpoint := [⟨47, true, (141397/1000000)⟩, ⟨258, true, (4213/15625)⟩, ⟨567, true, (118629/1000000)⟩, ⟨79, true, (96827/1000000)⟩, ⟨369, true, (33953/125000)⟩, ⟨367, true, (74911/500000)⟩, ⟨136, true, (120651/1000000)⟩, ⟨356, true, (8059/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨47, true, (141397/1000000)⟩, ⟨258, true, (4213/15625)⟩, ⟨567, true, (118629/1000000)⟩, ⟨79, true, (96827/1000000)⟩, ⟨369, true, (33953/125000)⟩, ⟨367, true, (74911/500000)⟩, ⟨136, true, (120651/1000000)⟩, ⟨356, true, (8059/31250)⟩, ⟨46, true, (214307/1000000)⟩, ⟨789, true, (127989/1000000)⟩, ⟨479, true, (13919/100000)⟩, ⟨379, true, (4727/31250)⟩, ⟨359, true, (25301/250000)⟩, ⟨137, true, (85337/500000)⟩, ⟨146, true, (275251/1000000)⟩, ⟨127, true, (70407/500000)⟩, ⟨14, true, (71383/500000)⟩, ⟨18, true, (56369/500000)⟩, ⟨13, true, (124103/1000000)⟩, ⟨245, true, (123587/500000)⟩, ⟨48, true, (128959/1000000)⟩, ⟨389, true, (4679/50000)⟩, ⟨138, true, (52067/500000)⟩, ⟨126, true, (47813/500000)⟩, ⟨236, true, (12399/125000)⟩, ⟨169, true, (344673/1000000)⟩, ⟨158, true, (355209/1000000)⟩, ⟨145, true, (178849/500000)⟩, ⟨289, true, (20713/50000)⟩, ⟨278, true, (351999/1000000)⟩, ⟨249, true, (468023/1000000)⟩, ⟨247, true, (49003/125000)⟩, ⟨58, true, (106837/250000)⟩, ⟨457, true, (85849/500000)⟩, ⟨357, true, (8279/40000)⟩, ⟨347, true, (39109/200000)⟩, ⟨67, true, (167943/1000000)⟩, ⟨37, true, (102729/500000)⟩, ⟨378, true, (96211/1000000)⟩, ⟨78, true, (165139/1000000)⟩, ⟨179, true, (33023/250000)⟩, ⟨168, true, (39331/250000)⟩, ⟨234, true, (284689/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 33, 35, 36, 41, 47, 50, 51, 54, 55, 56, 57, 59, 63, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 86, [82, 80, 24], ⟨23, true, (35649/125000)⟩⟩, ⟨.polynomial 65, [83, 9, 75], ⟨24, true, (400307/1000000)⟩⟩, ⟨.polynomial 66, [39, 5, 13], ⟨39, true, (453549/1000000)⟩⟩, ⟨.polynomial 67, [3, 82, 36], ⟨45, true, (81219/200000)⟩⟩, ⟨.polynomial 68, [4, 7, 14], ⟨49, true, (188707/500000)⟩⟩, ⟨.polynomial 18, [41, 8, 62], ⟨69, true, (35777/100000)⟩⟩, ⟨.polynomial 69, [45, 9, 15], ⟨89, true, (77991/200000)⟩⟩, ⟨.polynomial 70, [49, 52, 75], ⟨248, true, (128689/1000000)⟩⟩]
def state68 : List Endpoint := [⟨248, true, (128689/1000000)⟩, ⟨89, true, (77991/200000)⟩, ⟨69, true, (35777/100000)⟩, ⟨49, true, (188707/500000)⟩, ⟨45, true, (81219/200000)⟩, ⟨39, true, (453549/1000000)⟩, ⟨24, true, (400307/1000000)⟩, ⟨23, true, (35649/125000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 71, [32, 81, 13], ⟨237, true, (171007/500000)⟩⟩, ⟨.polynomial 90, [33, 61, 13], ⟨269, false, (382173/1000000)⟩⟩, ⟨.polynomial 87, [84, 33, 24], ⟨124, true, (463877/1000000)⟩⟩, ⟨.polynomial 21, [34, 83, 52], ⟨128, true, (6919/20000)⟩⟩, ⟨.polynomial 88, [46, 25, 74], ⟨135, true, (470649/1000000)⟩⟩, ⟨.polynomial 24, [26, 24, 53], ⟨139, true, (45403/100000)⟩⟩, ⟨.polynomial 91, [39, 4], ⟨129, true, (215909/1000000)⟩⟩, ⟨.polynomial 29, [14], ⟨234, true, (35649/125000)⟩⟩]
def state69 : List Endpoint := [⟨234, true, (35649/125000)⟩, ⟨129, true, (215909/1000000)⟩, ⟨139, true, (45403/100000)⟩, ⟨135, true, (470649/1000000)⟩, ⟨128, true, (6919/20000)⟩, ⟨124, true, (463877/1000000)⟩, ⟨269, false, (382173/1000000)⟩, ⟨237, true, (171007/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 30, [43], ⟨134, false, (321151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [73, 41, 97, 99, 13, 36, 87], ⟨456, true, (214717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [74, 42, 98, 100, 18, 49, 53], ⟨467, true, (41359/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [75, 43, 99, 101, 14, 49, 86], ⟨469, true, (141507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [76, 44, 100, 102, 52, 21, 86], ⟨568, true, (103711/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [77, 45, 101, 103, 98, 36, 34], ⟨167, true, (119927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [78, 46, 102, 104, 39, 10, 44], ⟨168, true, (157991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [79, 47, 103, 105, 62, 52, 61], ⟨678, true, (166873/1000000)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (166873/1000000)⟩, ⟨168, true, (157991/1000000)⟩, ⟨167, true, (119927/1000000)⟩, ⟨568, true, (103711/500000)⟩, ⟨469, true, (141507/500000)⟩, ⟨467, true, (41359/200000)⟩, ⟨456, true, (214717/1000000)⟩, ⟨134, false, (321151/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [80, 48, 104, 106, 17, 52, 45], ⟨689, true, (230221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [79, 59, 104, 62, 80, 9, 76], ⟨247, false, (18329/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [70, 28, 62, 105, 102, 87, 51], ⟨179, true, (26441/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 41, 50, 101, 11, 96], ⟨346, true, (134593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 9, 101, 102, 111, 44, 105], ⟨16, true, (10089/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 10, 102, 103, 13, 20], ⟨236, true, (99449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [4, 11, 103, 104, 19, 45], ⟨126, true, (95879/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [78, 93, 94, 64, 51, 63, 48], ⟨78, true, (10387/62500)⟩⟩]
def state71 : List Endpoint := [⟨78, true, (10387/62500)⟩, ⟨126, true, (95879/1000000)⟩, ⟨236, true, (99449/1000000)⟩, ⟨16, true, (10089/100000)⟩, ⟨346, true, (134593/1000000)⟩, ⟨179, true, (26441/200000)⟩, ⟨247, false, (18329/31250)⟩, ⟨689, true, (230221/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨78, true, (10387/62500)⟩, ⟨126, true, (95879/1000000)⟩, ⟨236, true, (99449/1000000)⟩, ⟨16, true, (10089/100000)⟩, ⟨346, true, (134593/1000000)⟩, ⟨179, true, (26441/200000)⟩, ⟨247, false, (18329/31250)⟩, ⟨689, true, (230221/1000000)⟩, ⟨678, true, (166873/1000000)⟩, ⟨168, true, (157991/1000000)⟩, ⟨167, true, (119927/1000000)⟩, ⟨568, true, (103711/500000)⟩, ⟨469, true, (141507/500000)⟩, ⟨467, true, (41359/200000)⟩, ⟨456, true, (214717/1000000)⟩, ⟨134, false, (321151/500000)⟩, ⟨234, true, (35649/125000)⟩, ⟨129, true, (215909/1000000)⟩, ⟨139, true, (45403/100000)⟩, ⟨135, true, (470649/1000000)⟩, ⟨124, true, (463877/1000000)⟩, ⟨248, true, (128689/1000000)⟩, ⟨69, true, (35777/100000)⟩, ⟨39, true, (453549/1000000)⟩, ⟨24, true, (400307/1000000)⟩, ⟨47, true, (141397/1000000)⟩, ⟨567, true, (118629/1000000)⟩, ⟨79, true, (96827/1000000)⟩, ⟨369, true, (33953/125000)⟩, ⟨367, true, (74911/500000)⟩, ⟨136, true, (120651/1000000)⟩, ⟨356, true, (8059/31250)⟩, ⟨46, true, (214307/1000000)⟩, ⟨789, true, (127989/1000000)⟩, ⟨479, true, (13919/100000)⟩, ⟨359, true, (25301/250000)⟩, ⟨146, true, (275251/1000000)⟩, ⟨13, true, (124103/1000000)⟩, ⟨138, true, (52067/500000)⟩, ⟨158, true, (355209/1000000)⟩, ⟨145, true, (178849/500000)⟩, ⟨457, true, (85849/500000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 50, 54, 58, 59, 65, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 60, 61, 41, 66, 64, 38], ⟨378, true, (96321/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 6, 35, 62, 80, 38, 24], ⟨37, true, (20653/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 7, 36, 63, 34, 5, 24], ⟨67, true, (84223/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [47, 8, 37, 64, 23, 20], ⟨127, true, (141433/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [48, 9, 38, 65, 71, 22], ⟨137, true, (42711/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [47, 60, 10, 15, 72, 9, 70], ⟨347, true, (195901/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [48, 61, 11, 16, 25, 37, 41], ⟨357, true, (208243/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [49, 62, 12, 17, 37, 53], ⟨137, false, (356981/1000000)⟩⟩]
def state72 : List Endpoint := [⟨137, false, (356981/1000000)⟩, ⟨357, true, (208243/1000000)⟩, ⟨347, true, (195901/1000000)⟩, ⟨137, true, (42711/250000)⟩, ⟨127, true, (141433/1000000)⟩, ⟨67, true, (84223/500000)⟩, ⟨37, true, (20653/100000)⟩, ⟨378, true, (96321/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [50, 63, 13, 18, 26, 36], ⟨379, true, (75931/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [51, 64, 14, 19, 49, 23, 71], ⟨457, true, (4303/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [52, 65, 15, 20, 49, 21, 67], ⟨578, true, (42449/250000)⟩⟩, ⟨.polynomial 32, [9, 88, 4], ⟨35, true, (507773/1000000)⟩⟩, ⟨.polynomial 33, [10, 39, 3], ⟨39, true, (455219/1000000)⟩⟩, ⟨.polynomial 34, [38, 90, 3], ⟨45, true, (406517/1000000)⟩⟩, ⟨.polynomial 35, [91, 11, 40], ⟨56, true, (15203/40000)⟩⟩, ⟨.polynomial 36, [92, 15, 4], ⟨58, true, (107247/250000)⟩⟩]
def state73 : List Endpoint := [⟨58, true, (107247/250000)⟩, ⟨56, true, (15203/40000)⟩, ⟨45, true, (406517/1000000)⟩, ⟨39, true, (455219/1000000)⟩, ⟨35, true, (507773/1000000)⟩, ⟨578, true, (42449/250000)⟩, ⟨457, true, (4303/25000)⟩, ⟨379, true, (75931/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 37, [13, 43, 71], ⟨69, true, (358273/1000000)⟩⟩, ⟨.polynomial 75, [19, 18, 47], ⟨123, true, (315979/1000000)⟩⟩, ⟨.polynomial 76, [20, 89, 47], ⟨237, true, (342271/1000000)⟩⟩, ⟨.polynomial 38, [91, 20, 55], ⟨124, true, (46413/100000)⟩⟩, ⟨.polynomial 39, [92, 91, 33], ⟨247, true, (78559/200000)⟩⟩, ⟨.polynomial 40, [93, 90, 33], ⟨249, true, (234507/500000)⟩⟩, ⟨.polynomial 41, [23, 92, 31], ⟨128, true, (34687/100000)⟩⟩, ⟨.polynomial 42, [94, 93, 31], ⟨278, true, (352873/1000000)⟩⟩]
def state74 : List Endpoint := [⟨278, true, (352873/1000000)⟩, ⟨128, true, (34687/100000)⟩, ⟨249, true, (234507/500000)⟩, ⟨247, true, (78559/200000)⟩, ⟨124, true, (46413/100000)⟩, ⟨237, true, (342271/1000000)⟩, ⟨123, true, (315979/1000000)⟩, ⟨69, true, (358273/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 43, [94, 93, 31], ⟨289, true, (416221/1000000)⟩⟩, ⟨.polynomial 44, [20, 16, 30], ⟨139, true, (454911/1000000)⟩⟩, ⟨.polynomial 45, [16, 87, 86], ⟨145, true, (8953/25000)⟩⟩, ⟨.polynomial 77, [88, 61, 32], ⟨149, true, (72879/200000)⟩⟩, ⟨.polynomial 46, [88, 17, 84], ⟨158, true, (88949/250000)⟩⟩, ⟨.polynomial 47, [39, 34, 84], ⟨169, true, (86283/250000)⟩⟩, ⟨.polynomial 48, [86, 35, 63], ⟨189, true, (176597/500000)⟩⟩, ⟨.polynomial 78, [47, 102, 12, 103, 37], ⟨236, true, (9949/100000)⟩⟩]
def state75 : List Endpoint := [⟨236, true, (9949/100000)⟩, ⟨189, true, (176597/500000)⟩, ⟨169, true, (86283/250000)⟩, ⟨158, true, (88949/250000)⟩, ⟨149, true, (72879/200000)⟩, ⟨145, true, (8953/25000)⟩, ⟨139, true, (454911/1000000)⟩, ⟨289, true, (416221/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨236, true, (9949/100000)⟩, ⟨189, true, (176597/500000)⟩, ⟨169, true, (86283/250000)⟩, ⟨158, true, (88949/250000)⟩, ⟨149, true, (72879/200000)⟩, ⟨145, true, (8953/25000)⟩, ⟨139, true, (454911/1000000)⟩, ⟨289, true, (416221/1000000)⟩, ⟨278, true, (352873/1000000)⟩, ⟨128, true, (34687/100000)⟩, ⟨249, true, (234507/500000)⟩, ⟨247, true, (78559/200000)⟩, ⟨124, true, (46413/100000)⟩, ⟨123, true, (315979/1000000)⟩, ⟨69, true, (358273/1000000)⟩, ⟨58, true, (107247/250000)⟩, ⟨56, true, (15203/40000)⟩, ⟨45, true, (406517/1000000)⟩, ⟨39, true, (455219/1000000)⟩, ⟨35, true, (507773/1000000)⟩, ⟨457, true, (4303/25000)⟩, ⟨137, false, (356981/1000000)⟩, ⟨357, true, (208243/1000000)⟩, ⟨347, true, (195901/1000000)⟩, ⟨127, true, (141433/1000000)⟩, ⟨67, true, (84223/500000)⟩, ⟨37, true, (20653/100000)⟩, ⟨378, true, (96321/1000000)⟩, ⟨78, true, (10387/62500)⟩, ⟨16, true, (10089/100000)⟩, ⟨179, true, (26441/200000)⟩, ⟨247, false, (18329/31250)⟩, ⟨689, true, (230221/1000000)⟩, ⟨678, true, (166873/1000000)⟩, ⟨469, true, (141507/500000)⟩, ⟨467, true, (41359/200000)⟩, ⟨134, false, (321151/500000)⟩, ⟨234, true, (35649/125000)⟩, ⟨129, true, (215909/1000000)⟩, ⟨248, true, (128689/1000000)⟩, ⟨24, true, (400307/1000000)⟩, ⟨369, true, (33953/125000)⟩, ⟨136, true, (120651/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 31, 32, 35, 37, 38, 39, 40, 44, 45, 47, 48, 49, 53, 56, 60, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 92, [12, 71, 72, 24, 31], ⟨126, true, (48009/500000)⟩⟩, ⟨.polynomial 2, [14, 67, 74, 68, 53], ⟨138, true, (10433/100000)⟩⟩, ⟨.polynomial 94, [68, 8, 67, 0, 38], ⟨389, true, (46973/500000)⟩⟩, ⟨.polynomial 79, [43, 66, 20, 42, 53], ⟨48, true, (32443/250000)⟩⟩, ⟨.polynomial 50, [41, 9, 16, 72, 40], ⟨245, true, (3879/15625)⟩⟩, ⟨.polynomial 80, [85, 11, 79, 18, 53], ⟨13, true, (124557/1000000)⟩⟩, ⟨.polynomial 51, [86, 7, 80, 15, 54], ⟨18, true, (113113/1000000)⟩⟩, ⟨.polynomial 52, [1, 68, 82, 74, 28], ⟨14, true, (143017/1000000)⟩⟩]
def state76 : List Endpoint := [⟨14, true, (143017/1000000)⟩, ⟨18, true, (113113/1000000)⟩, ⟨13, true, (124557/1000000)⟩, ⟨245, true, (3879/15625)⟩, ⟨48, true, (32443/250000)⟩, ⟨389, true, (46973/500000)⟩, ⟨138, true, (10433/100000)⟩, ⟨126, true, (48009/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 93, [20, 38, 46, 69, 53], ⟨127, true, (141491/1000000)⟩⟩, ⟨.polynomial 5, [76, 11, 51, 13, 56], ⟨146, true, (276007/1000000)⟩⟩, ⟨.polynomial 53, [77, 40, 16, 71, 55], ⟨137, true, (85493/500000)⟩⟩, ⟨.polynomial 82, [76, 70, 17, 73, 56], ⟨359, true, (101433/1000000)⟩⟩, ⟨.polynomial 83, [18, 68, 53, 42, 55], ⟨379, true, (152021/1000000)⟩⟩, ⟨.polynomial 84, [75, 15, 47, 72, 58], ⟨569, true, (101493/1000000)⟩⟩, ⟨.polynomial 54, [49, 90, 70, 31, 48, 91, 58], ⟨479, true, (34907/250000)⟩⟩, ⟨.polynomial 55, [48, 91, 47, 92, 71, 30, 59], ⟨789, true, (64343/500000)⟩⟩]
def state77 : List Endpoint := [⟨789, true, (64343/500000)⟩, ⟨479, true, (34907/250000)⟩, ⟨569, true, (101493/1000000)⟩, ⟨379, true, (152021/1000000)⟩, ⟨359, true, (101433/1000000)⟩, ⟨137, true, (85493/500000)⟩, ⟨146, true, (276007/1000000)⟩, ⟨127, true, (141491/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 56, [53, 30, 81, 95, 26, 94, 67], ⟨46, true, (53743/250000)⟩⟩, ⟨.polynomial 57, [36, 89, 33, 54, 95, 12, 71], ⟨356, true, (16187/62500)⟩⟩, ⟨.polynomial 58, [12, 90, 47, 55, 96, 30, 72], ⟨136, true, (30261/250000)⟩⟩, ⟨.polynomial 59, [97, 30, 44, 56, 45, 91, 73], ⟨367, true, (94/625)⟩⟩, ⟨.polynomial 60, [98, 30, 34, 57, 38, 92, 74], ⟨369, true, (68163/250000)⟩⟩, ⟨.polynomial 85, [98, 25, 79, 13, 97, 82, 67], ⟨79, true, (97011/1000000)⟩⟩, ⟨.polynomial 16, [78, 27, 80, 12, 8, 83, 67], ⟨567, true, (59429/500000)⟩⟩, ⟨.polynomial 62, [60, 26, 35, 87, 36, 86, 59], ⟨258, true, (67733/250000)⟩⟩]
def state78 : List Endpoint := [⟨258, true, (67733/250000)⟩, ⟨567, true, (59429/500000)⟩, ⟨79, true, (97011/1000000)⟩, ⟨369, true, (68163/250000)⟩, ⟨367, true, (94/625)⟩, ⟨136, true, (30261/250000)⟩, ⟨356, true, (16187/62500)⟩, ⟨46, true, (53743/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 63, [16, 80, 85, 38, 99, 58, 67], ⟨47, true, (70883/500000)⟩⟩, ⟨.polynomial 95, [80, 65, 62], ⟨34, true, (63023/250000)⟩⟩, ⟨.polynomial 86, [105, 104, 26], ⟨23, true, (28549/100000)⟩⟩, ⟨.polynomial 65, [106, 10, 99], ⟨24, true, (100243/250000)⟩⟩, ⟨.polynomial 66, [54, 6, 15], ⟨39, true, (227781/500000)⟩⟩, ⟨.polynomial 67, [4, 106, 49], ⟨45, true, (203443/500000)⟩⟩, ⟨.polynomial 68, [5, 8, 15], ⟨49, true, (75681/200000)⟩⟩, ⟨.polynomial 18, [56, 9, 87], ⟨69, true, (358457/1000000)⟩⟩]
def state79 : List Endpoint := [⟨69, true, (358457/1000000)⟩, ⟨49, true, (75681/200000)⟩, ⟨45, true, (203443/500000)⟩, ⟨39, true, (227781/500000)⟩, ⟨24, true, (100243/250000)⟩, ⟨23, true, (28549/100000)⟩, ⟨34, true, (63023/250000)⟩, ⟨47, true, (70883/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 69, [60, 10, 16], ⟨89, true, (391889/1000000)⟩⟩, ⟨.polynomial 71, [33, 104, 13], ⟨237, true, (34289/100000)⟩⟩, ⟨.polynomial 90, [34, 85, 13], ⟨269, false, (380847/1000000)⟩⟩, ⟨.polynomial 87, [107, 34, 25], ⟨124, true, (18601/40000)⟩⟩, ⟨.polynomial 88, [58, 25, 96], ⟨135, true, (472229/1000000)⟩⟩, ⟨.polynomial 24, [26, 24, 67], ⟨139, true, (113803/250000)⟩⟩, ⟨.polynomial 91, [40, 3], ⟨129, true, (54161/250000)⟩⟩, ⟨.polynomial 29, [12], ⟨234, true, (28549/100000)⟩⟩]
def state80 : List Endpoint := [⟨234, true, (28549/100000)⟩, ⟨129, true, (54161/250000)⟩, ⟨139, true, (113803/250000)⟩, ⟨135, true, (472229/1000000)⟩, ⟨124, true, (18601/40000)⟩, ⟨269, false, (380847/1000000)⟩, ⟨237, true, (34289/100000)⟩, ⟨89, true, (391889/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨234, true, (28549/100000)⟩, ⟨129, true, (54161/250000)⟩, ⟨139, true, (113803/250000)⟩, ⟨135, true, (472229/1000000)⟩, ⟨124, true, (18601/40000)⟩, ⟨237, true, (34289/100000)⟩, ⟨89, true, (391889/1000000)⟩, ⟨69, true, (358457/1000000)⟩, ⟨49, true, (75681/200000)⟩, ⟨45, true, (203443/500000)⟩, ⟨39, true, (227781/500000)⟩, ⟨24, true, (100243/250000)⟩, ⟨34, true, (63023/250000)⟩, ⟨47, true, (70883/500000)⟩, ⟨258, true, (67733/250000)⟩, ⟨567, true, (59429/500000)⟩, ⟨79, true, (97011/1000000)⟩, ⟨369, true, (68163/250000)⟩, ⟨367, true, (94/625)⟩, ⟨136, true, (30261/250000)⟩, ⟨356, true, (16187/62500)⟩, ⟨46, true, (53743/250000)⟩, ⟨479, true, (34907/250000)⟩, ⟨359, true, (101433/1000000)⟩, ⟨137, true, (85493/500000)⟩, ⟨146, true, (276007/1000000)⟩, ⟨127, true, (141491/1000000)⟩, ⟨14, true, (143017/1000000)⟩, ⟨18, true, (113113/1000000)⟩, ⟨13, true, (124557/1000000)⟩, ⟨245, true, (3879/15625)⟩, ⟨48, true, (32443/250000)⟩, ⟨389, true, (46973/500000)⟩, ⟨126, true, (48009/500000)⟩, ⟨236, true, (9949/100000)⟩, ⟨169, true, (86283/250000)⟩, ⟨158, true, (88949/250000)⟩, ⟨145, true, (8953/25000)⟩, ⟨289, true, (416221/1000000)⟩, ⟨278, true, (352873/1000000)⟩, ⟨249, true, (234507/500000)⟩, ⟨247, true, (78559/200000)⟩, ⟨58, true, (107247/250000)⟩, ⟨457, true, (4303/25000)⟩, ⟨357, true, (208243/1000000)⟩, ⟨347, true, (195901/1000000)⟩, ⟨67, true, (84223/500000)⟩, ⟨37, true, (20653/100000)⟩, ⟨378, true, (96321/1000000)⟩, ⟨78, true, (10387/62500)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 45, 47, 48, 50, 51, 55, 60, 62, 63, 65, 66, 67, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 30, [37], ⟨134, false, (16047/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [63, 35, 86, 87, 10, 31, 76], ⟨456, true, (8613/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 36, 87, 88, 15, 43, 47], ⟨467, true, (207247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [65, 37, 88, 89, 11, 43, 75], ⟨469, true, (56719/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [66, 38, 89, 90, 46, 18, 75], ⟨568, true, (208307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [67, 39, 90, 91, 87, 31, 29], ⟨167, true, (120139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [68, 40, 91, 92, 55, 45, 54], ⟨678, true, (16741/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [69, 41, 92, 93, 13, 45, 39], ⟨689, true, (231493/1000000)⟩⟩]
def state81 : List Endpoint := [⟨689, true, (231493/1000000)⟩, ⟨678, true, (16741/100000)⟩, ⟨167, true, (120139/1000000)⟩, ⟨568, true, (208307/1000000)⟩, ⟨469, true, (56719/200000)⟩, ⟨467, true, (207247/1000000)⟩, ⟨456, true, (8613/40000)⟩, ⟨134, false, (16047/25000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [68, 52, 92, 55, 69, 8, 65], ⟨247, false, (586497/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [60, 24, 55, 93, 90, 75, 44], ⟨179, true, (33069/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [66, 35, 43, 89, 10, 84], ⟨346, true, (134933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 8, 89, 90, 98, 38, 93], ⟨16, true, (100931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 9, 90, 91, 12, 17], ⟨236, true, (99641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [4, 10, 91, 92, 17, 39], ⟨126, true, (48087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [67, 81, 82, 57, 45, 56, 42], ⟨78, true, (83421/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [67, 5, 37, 83, 27, 44, 25], ⟨37, true, (51837/250000)⟩⟩]
def state82 : List Endpoint := [⟨37, true, (51837/250000)⟩, ⟨78, true, (83421/500000)⟩, ⟨126, true, (48087/500000)⟩, ⟨236, true, (99641/1000000)⟩, ⟨16, true, (100931/1000000)⟩, ⟨346, true, (134933/1000000)⟩, ⟨179, true, (33069/250000)⟩, ⟨247, false, (586497/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [68, 6, 38, 84, 37, 4, 23], ⟨67, true, (42187/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [69, 7, 39, 85, 21, 18], ⟨127, true, (141873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [70, 8, 40, 86, 92, 20], ⟨137, true, (171087/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [69, 82, 9, 13, 93, 8, 91], ⟨347, true, (39223/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [70, 83, 10, 14, 23, 40, 43], ⟨357, true, (208963/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [71, 84, 11, 15, 40, 75], ⟨137, false, (11149/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [72, 85, 12, 16, 24, 39], ⟨379, true, (76189/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [73, 86, 13, 17, 60, 21, 92], ⟨457, true, (17237/100000)⟩⟩]
def state83 : List Endpoint := [⟨457, true, (17237/100000)⟩, ⟨379, true, (76189/500000)⟩, ⟨137, false, (11149/31250)⟩, ⟨357, true, (208963/1000000)⟩, ⟨347, true, (39223/200000)⟩, ⟨137, true, (171087/1000000)⟩, ⟨127, true, (141873/1000000)⟩, ⟨67, true, (42187/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨457, true, (17237/100000)⟩, ⟨379, true, (76189/500000)⟩, ⟨137, false, (11149/31250)⟩, ⟨357, true, (208963/1000000)⟩, ⟨347, true, (39223/200000)⟩, ⟨137, true, (171087/1000000)⟩, ⟨127, true, (141873/1000000)⟩, ⟨67, true, (42187/250000)⟩, ⟨37, true, (51837/250000)⟩, ⟨78, true, (83421/500000)⟩, ⟨126, true, (48087/500000)⟩, ⟨236, true, (99641/1000000)⟩, ⟨16, true, (100931/1000000)⟩, ⟨179, true, (33069/250000)⟩, ⟨247, false, (586497/1000000)⟩, ⟨689, true, (231493/1000000)⟩, ⟨678, true, (16741/100000)⟩, ⟨167, true, (120139/1000000)⟩, ⟨568, true, (208307/1000000)⟩, ⟨469, true, (56719/200000)⟩, ⟨467, true, (207247/1000000)⟩, ⟨134, false, (16047/25000)⟩, ⟨234, true, (28549/100000)⟩, ⟨129, true, (54161/250000)⟩, ⟨24, true, (100243/250000)⟩, ⟨47, true, (70883/500000)⟩, ⟨567, true, (59429/500000)⟩, ⟨79, true, (97011/1000000)⟩, ⟨369, true, (68163/250000)⟩, ⟨367, true, (94/625)⟩, ⟨136, true, (30261/250000)⟩, ⟨479, true, (34907/250000)⟩, ⟨146, true, (276007/1000000)⟩, ⟨158, true, (88949/250000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 35, 37, 39, 40, 41, 42, 43, 46, 49, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [34, 47, 13, 17, 33, 18, 48], ⟨578, true, (34029/200000)⟩⟩, ⟨.polynomial 32, [9, 68, 4], ⟨35, true, (509311/1000000)⟩⟩, ⟨.polynomial 33, [10, 29, 3], ⟨39, true, (456737/1000000)⟩⟩, ⟨.polynomial 34, [28, 70, 3], ⟨45, true, (12723/31250)⟩⟩, ⟨.polynomial 35, [71, 11, 30], ⟨56, true, (190303/500000)⟩⟩, ⟨.polynomial 36, [72, 14, 4], ⟨58, true, (429987/1000000)⟩⟩, ⟨.polynomial 37, [13, 33, 53], ⟨69, true, (358759/1000000)⟩⟩, ⟨.polynomial 75, [18, 17, 37], ⟨123, true, (316859/1000000)⟩⟩]
def state84 : List Endpoint := [⟨123, true, (316859/1000000)⟩, ⟨69, true, (358759/1000000)⟩, ⟨58, true, (429987/1000000)⟩, ⟨56, true, (190303/500000)⟩, ⟨45, true, (12723/31250)⟩, ⟨39, true, (456737/1000000)⟩, ⟨35, true, (509311/1000000)⟩, ⟨578, true, (34029/200000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 76, [19, 69, 37], ⟨237, true, (343041/1000000)⟩⟩, ⟨.polynomial 38, [71, 19, 41], ⟨124, true, (465181/1000000)⟩⟩, ⟨.polynomial 39, [72, 71, 30], ⟨247, true, (393247/1000000)⟩⟩, ⟨.polynomial 40, [73, 70, 30], ⟨249, true, (93919/200000)⟩⟩, ⟨.polynomial 43, [72, 71, 27], ⟨289, true, (417493/1000000)⟩⟩, ⟨.polynomial 44, [18, 14, 26], ⟨139, true, (455741/1000000)⟩⟩, ⟨.polynomial 45, [14, 66, 65], ⟨145, true, (35837/100000)⟩⟩, ⟨.polynomial 77, [67, 46, 28], ⟨149, true, (45613/125000)⟩⟩]
def state85 : List Endpoint := [⟨149, true, (45613/125000)⟩, ⟨145, true, (35837/100000)⟩, ⟨139, true, (455741/1000000)⟩, ⟨289, true, (417493/1000000)⟩, ⟨249, true, (93919/200000)⟩, ⟨247, true, (393247/1000000)⟩, ⟨124, true, (465181/1000000)⟩, ⟨237, true, (343041/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 47, [33, 29, 63], ⟨169, true, (69083/200000)⟩⟩, ⟨.polynomial 78, [39, 78, 8, 79, 31], ⟨236, true, (19933/200000)⟩⟩, ⟨.polynomial 92, [8, 79, 80, 24, 32], ⟨126, true, (96259/1000000)⟩⟩, ⟨.polynomial 2, [11, 75, 82, 76, 62], ⟨138, true, (52227/500000)⟩⟩, ⟨.polynomial 94, [76, 6, 75, 0, 41], ⟨389, true, (94161/1000000)⟩⟩, ⟨.polynomial 50, [43, 6, 11, 79, 42], ⟨245, true, (248899/1000000)⟩⟩, ⟨.polynomial 80, [92, 8, 86, 14, 61], ⟨13, true, (124833/1000000)⟩⟩, ⟨.polynomial 52, [0, 75, 88, 80, 25], ⟨14, true, (5727/40000)⟩⟩]
def state86 : List Endpoint := [⟨14, true, (5727/40000)⟩, ⟨13, true, (124833/1000000)⟩, ⟨245, true, (248899/1000000)⟩, ⟨389, true, (94161/1000000)⟩, ⟨138, true, (52227/500000)⟩, ⟨126, true, (96259/1000000)⟩, ⟨236, true, (19933/200000)⟩, ⟨169, true, (69083/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 93, [14, 37, 47, 76, 60], ⟨127, true, (35477/250000)⟩⟩, ⟨.polynomial 5, [82, 8, 55, 9, 63], ⟨146, true, (138239/500000)⟩⟩, ⟨.polynomial 53, [83, 39, 12, 78, 62], ⟨137, true, (171173/1000000)⟩⟩, ⟨.polynomial 82, [82, 77, 13, 80, 63], ⟨359, true, (101567/1000000)⟩⟩, ⟨.polynomial 83, [14, 75, 56, 41, 62], ⟨379, true, (152473/1000000)⟩⟩, ⟨.polynomial 84, [82, 12, 48, 79, 65], ⟨569, true, (1588/15625)⟩⟩, ⟨.polynomial 54, [50, 96, 77, 26, 49, 97, 65], ⟨479, true, (69943/500000)⟩⟩, ⟨.polynomial 55, [47, 97, 46, 98, 78, 25, 66], ⟨789, true, (129123/1000000)⟩⟩]
def state87 : List Endpoint := [⟨789, true, (129123/1000000)⟩, ⟨479, true, (69943/500000)⟩, ⟨569, true, (1588/15625)⟩, ⟨379, true, (152473/1000000)⟩, ⟨359, true, (101567/1000000)⟩, ⟨137, true, (171173/1000000)⟩, ⟨146, true, (138239/500000)⟩, ⟨127, true, (35477/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨789, true, (129123/1000000)⟩, ⟨479, true, (69943/500000)⟩, ⟨569, true, (1588/15625)⟩, ⟨379, true, (152473/1000000)⟩, ⟨359, true, (101567/1000000)⟩, ⟨137, true, (171173/1000000)⟩, ⟨146, true, (138239/500000)⟩, ⟨127, true, (35477/250000)⟩, ⟨14, true, (5727/40000)⟩, ⟨13, true, (124833/1000000)⟩, ⟨245, true, (248899/1000000)⟩, ⟨389, true, (94161/1000000)⟩, ⟨126, true, (96259/1000000)⟩, ⟨236, true, (19933/200000)⟩, ⟨169, true, (69083/200000)⟩, ⟨149, true, (45613/125000)⟩, ⟨145, true, (35837/100000)⟩, ⟨289, true, (417493/1000000)⟩, ⟨249, true, (93919/200000)⟩, ⟨247, true, (393247/1000000)⟩, ⟨124, true, (465181/1000000)⟩, ⟨69, true, (358759/1000000)⟩, ⟨56, true, (190303/500000)⟩, ⟨39, true, (456737/1000000)⟩, ⟨35, true, (509311/1000000)⟩, ⟨457, true, (17237/100000)⟩, ⟨357, true, (208963/1000000)⟩, ⟨347, true, (39223/200000)⟩, ⟨67, true, (42187/250000)⟩, ⟨37, true, (51837/250000)⟩, ⟨78, true, (83421/500000)⟩, ⟨16, true, (100931/1000000)⟩, ⟨179, true, (33069/250000)⟩, ⟨469, true, (56719/200000)⟩, ⟨234, true, (28549/100000)⟩, ⟨24, true, (100243/250000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 27, 29, 30, 32, 35, 36, 39, 40, 41, 44, 45, 51, 54, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 56, [34, 21, 55, 69, 18, 68, 44], ⟨46, true, (215369/1000000)⟩⟩, ⟨.polynomial 57, [25, 63, 23, 35, 69, 11, 47], ⟨356, true, (25967/100000)⟩⟩, ⟨.polynomial 58, [11, 64, 33, 36, 70, 22, 48], ⟨136, true, (30321/250000)⟩⟩, ⟨.polynomial 59, [71, 22, 31, 37, 32, 65, 49], ⟨367, true, (150769/1000000)⟩⟩, ⟨.polynomial 60, [72, 22, 25, 38, 27, 66, 50], ⟨369, true, (273291/1000000)⟩⟩, ⟨.polynomial 85, [72, 20, 54, 13, 71, 57, 44], ⟨79, true, (97119/1000000)⟩⟩, ⟨.polynomial 16, [54, 22, 55, 12, 8, 58, 44], ⟨567, true, (118997/1000000)⟩⟩, ⟨.polynomial 63, [15, 55, 59, 28, 72, 40, 43], ⟨47, true, (141987/1000000)⟩⟩]
def state88 : List Endpoint := [⟨47, true, (141987/1000000)⟩, ⟨567, true, (118997/1000000)⟩, ⟨79, true, (97119/1000000)⟩, ⟨369, true, (273291/1000000)⟩, ⟨367, true, (150769/1000000)⟩, ⟨136, true, (30321/250000)⟩, ⟨356, true, (25967/100000)⟩, ⟨46, true, (215369/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 95, [55, 43, 42], ⟨34, true, (50611/200000)⟩⟩, ⟨.polynomial 86, [78, 77, 22], ⟨23, true, (57133/200000)⟩⟩, ⟨.polynomial 66, [39, 4, 13], ⟨39, true, (22847/50000)⟩⟩, ⟨.polynomial 67, [3, 78, 36], ⟨45, true, (407357/1000000)⟩⟩, ⟨.polynomial 68, [4, 6, 13], ⟨49, true, (23687/62500)⟩⟩, ⟨.polynomial 18, [41, 7, 61], ⟨69, true, (358867/1000000)⟩⟩, ⟨.polynomial 69, [44, 8, 14], ⟨89, true, (98271/250000)⟩⟩, ⟨.polynomial 71, [28, 76, 11], ⟨237, true, (171717/500000)⟩⟩]
def state89 : List Endpoint := [⟨237, true, (171717/500000)⟩, ⟨89, true, (98271/250000)⟩, ⟨69, true, (358867/1000000)⟩, ⟨49, true, (23687/62500)⟩, ⟨45, true, (407357/1000000)⟩, ⟨39, true, (22847/50000)⟩, ⟨23, true, (57133/200000)⟩, ⟨34, true, (50611/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 90, [29, 60, 11], ⟨269, false, (380033/1000000)⟩⟩, ⟨.polynomial 87, [79, 29, 23], ⟨124, true, (465737/1000000)⟩⟩, ⟨.polynomial 88, [44, 23, 69], ⟨135, true, (29571/62500)⟩⟩, ⟨.polynomial 24, [24, 22, 51], ⟨139, true, (227961/500000)⟩⟩, ⟨.polynomial 91, [34, 3], ⟨129, true, (217097/1000000)⟩⟩, ⟨.polynomial 29, [11], ⟨234, true, (57133/200000)⟩⟩, ⟨.polynomial 30, [38], ⟨134, false, (64163/100000)⟩⟩, ⟨.polynomial 96, [4], ⟨345, false, (32929/62500)⟩⟩]
def state90 : List Endpoint := [⟨345, false, (32929/62500)⟩, ⟨134, false, (64163/100000)⟩, ⟨234, true, (57133/200000)⟩, ⟨129, true, (217097/1000000)⟩, ⟨139, true, (227961/500000)⟩, ⟨135, true, (29571/62500)⟩, ⟨124, true, (465737/1000000)⟩, ⟨269, false, (380033/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [71, 37, 92, 93, 12, 34, 82], ⟨456, true, (107843/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [72, 38, 93, 94, 17, 44, 52], ⟨467, true, (51879/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [73, 39, 94, 95, 13, 44, 81], ⟨469, true, (283937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [74, 40, 95, 96, 92, 34, 32], ⟨167, true, (30067/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [75, 41, 96, 97, 13, 45, 39], ⟨689, true, (5807/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [74, 55, 96, 58, 75, 7, 72], ⟨247, false, (293239/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [67, 23, 58, 97, 94, 80, 44], ⟨179, true, (827/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [73, 37, 43, 93, 9, 88], ⟨346, true, (135141/1000000)⟩⟩]
def state91 : List Endpoint := [⟨346, true, (135141/1000000)⟩, ⟨179, true, (827/6250)⟩, ⟨247, false, (293239/500000)⟩, ⟨689, true, (5807/25000)⟩, ⟨167, true, (30067/250000)⟩, ⟨469, true, (283937/1000000)⟩, ⟨467, true, (51879/250000)⟩, ⟨456, true, (107843/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨346, true, (135141/1000000)⟩, ⟨179, true, (827/6250)⟩, ⟨247, false, (293239/500000)⟩, ⟨689, true, (5807/25000)⟩, ⟨167, true, (30067/250000)⟩, ⟨469, true, (283937/1000000)⟩, ⟨467, true, (51879/250000)⟩, ⟨456, true, (107843/500000)⟩, ⟨345, false, (32929/62500)⟩, ⟨134, false, (64163/100000)⟩, ⟨234, true, (57133/200000)⟩, ⟨129, true, (217097/1000000)⟩, ⟨139, true, (227961/500000)⟩, ⟨135, true, (29571/62500)⟩, ⟨124, true, (465737/1000000)⟩, ⟨237, true, (171717/500000)⟩, ⟨69, true, (358867/1000000)⟩, ⟨39, true, (22847/50000)⟩, ⟨34, true, (50611/200000)⟩, ⟨47, true, (141987/1000000)⟩, ⟨79, true, (97119/1000000)⟩, ⟨369, true, (273291/1000000)⟩, ⟨367, true, (150769/1000000)⟩, ⟨136, true, (30321/250000)⟩, ⟨356, true, (25967/100000)⟩, ⟨46, true, (215369/1000000)⟩, ⟨479, true, (69943/500000)⟩, ⟨359, true, (101567/1000000)⟩, ⟨146, true, (138239/500000)⟩, ⟨127, true, (35477/250000)⟩, ⟨14, true, (5727/40000)⟩, ⟨13, true, (124833/1000000)⟩, ⟨145, true, (35837/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 23, 24, 26, 27, 28, 29, 30, 31, 33, 36, 38, 39, 40, 41, 48, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [2, 6, 56, 57, 65, 30, 60], ⟨16, true, (25239/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [3, 7, 57, 58, 11, 16], ⟨236, true, (49879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [4, 8, 58, 59, 16, 31], ⟨126, true, (24089/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [38, 4, 29, 50, 21, 34, 20], ⟨37, true, (20797/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [39, 5, 30, 51, 29, 3, 20], ⟨67, true, (16893/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [40, 6, 31, 52, 57, 17], ⟨137, true, (34247/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [39, 49, 7, 10, 58, 6, 56], ⟨347, true, (196247/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [40, 50, 8, 11, 20, 31, 34], ⟨357, true, (20939/100000)⟩⟩]
def state92 : List Endpoint := [⟨357, true, (20939/100000)⟩, ⟨347, true, (196247/1000000)⟩, ⟨137, true, (34247/200000)⟩, ⟨67, true, (16893/100000)⟩, ⟨37, true, (20797/100000)⟩, ⟨126, true, (24089/250000)⟩, ⟨236, true, (49879/500000)⟩, ⟨16, true, (25239/250000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [41, 51, 9, 12, 31, 45], ⟨137, false, (356637/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [42, 52, 10, 13, 21, 30], ⟨379, true, (76347/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [43, 53, 11, 14, 42, 17, 58], ⟨457, true, (86259/500000)⟩⟩, ⟨.polynomial 33, [7, 31, 1], ⟨39, true, (457783/1000000)⟩⟩, ⟨.polynomial 34, [31, 74, 1], ⟨45, true, (81501/200000)⟩⟩, ⟨.polynomial 37, [8, 33, 56], ⟨69, true, (359049/1000000)⟩⟩, ⟨.polynomial 75, [12, 11, 37], ⟨123, true, (158699/500000)⟩⟩, ⟨.polynomial 76, [13, 71, 37], ⟨237, true, (343527/1000000)⟩⟩]
def state93 : List Endpoint := [⟨237, true, (343527/1000000)⟩, ⟨123, true, (158699/500000)⟩, ⟨69, true, (359049/1000000)⟩, ⟨45, true, (81501/200000)⟩, ⟨39, true, (457783/1000000)⟩, ⟨457, true, (86259/500000)⟩, ⟨379, true, (76347/500000)⟩, ⟨137, false, (356637/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 38, [73, 13, 44], ⟨124, true, (232917/500000)⟩⟩, ⟨.polynomial 39, [74, 73, 23], ⟨247, true, (98379/250000)⟩⟩, ⟨.polynomial 40, [75, 72, 23], ⟨249, true, (469937/1000000)⟩⟩, ⟨.polynomial 43, [74, 73, 22], ⟨289, true, (10457/25000)⟩⟩, ⟨.polynomial 44, [14, 10, 21], ⟨139, true, (456249/1000000)⟩⟩, ⟨.polynomial 45, [10, 68, 67], ⟨145, true, (179259/500000)⟩⟩, ⟨.polynomial 77, [69, 48, 23], ⟨149, true, (182603/500000)⟩⟩, ⟨.polynomial 47, [27, 24, 66], ⟨169, true, (86397/250000)⟩⟩]
def state94 : List Endpoint := [⟨169, true, (86397/250000)⟩, ⟨149, true, (182603/500000)⟩, ⟨145, true, (179259/500000)⟩, ⟨139, true, (456249/1000000)⟩, ⟨289, true, (10457/25000)⟩, ⟨249, true, (469937/1000000)⟩, ⟨247, true, (98379/250000)⟩, ⟨124, true, (232917/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 78, [34, 80, 8, 81, 26], ⟨236, true, (99773/1000000)⟩⟩, ⟨.polynomial 50, [35, 3, 8, 78, 34], ⟨245, true, (49857/200000)⟩⟩, ⟨.polynomial 97, [78, 75, 77, 4, 34], ⟨148, true, (691/5000)⟩⟩, ⟨.polynomial 80, [92, 6, 86, 12, 65], ⟨13, true, (62501/500000)⟩⟩, ⟨.polynomial 52, [0, 75, 88, 80, 19], ⟨14, true, (143271/1000000)⟩⟩, ⟨.polynomial 93, [12, 30, 40, 76, 64], ⟨127, true, (142167/1000000)⟩⟩, ⟨.polynomial 5, [82, 6, 53, 7, 67], ⟨146, true, (69191/250000)⟩⟩, ⟨.polynomial 53, [83, 32, 10, 78, 66], ⟨137, true, (171287/1000000)⟩⟩]
def state95 : List Endpoint := [⟨137, true, (171287/1000000)⟩, ⟨146, true, (69191/250000)⟩, ⟨127, true, (142167/1000000)⟩, ⟨14, true, (143271/1000000)⟩, ⟨13, true, (62501/500000)⟩, ⟨148, true, (691/5000)⟩, ⟨245, true, (49857/200000)⟩, ⟨236, true, (99773/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨137, true, (171287/1000000)⟩, ⟨146, true, (69191/250000)⟩, ⟨127, true, (142167/1000000)⟩, ⟨14, true, (143271/1000000)⟩, ⟨13, true, (62501/500000)⟩, ⟨148, true, (691/5000)⟩, ⟨245, true, (49857/200000)⟩, ⟨236, true, (99773/1000000)⟩, ⟨169, true, (86397/250000)⟩, ⟨149, true, (182603/500000)⟩, ⟨145, true, (179259/500000)⟩, ⟨139, true, (456249/1000000)⟩, ⟨289, true, (10457/25000)⟩, ⟨249, true, (469937/1000000)⟩, ⟨247, true, (98379/250000)⟩, ⟨124, true, (232917/500000)⟩, ⟨69, true, (359049/1000000)⟩, ⟨45, true, (81501/200000)⟩, ⟨39, true, (457783/1000000)⟩, ⟨457, true, (86259/500000)⟩, ⟨357, true, (20939/100000)⟩, ⟨347, true, (196247/1000000)⟩, ⟨67, true, (16893/100000)⟩, ⟨37, true, (20797/100000)⟩, ⟨16, true, (25239/250000)⟩, ⟨179, true, (827/6250)⟩, ⟨469, true, (283937/1000000)⟩, ⟨467, true, (51879/250000)⟩, ⟨234, true, (57133/200000)⟩, ⟨369, true, (273291/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 24, 25, 27, 28, 31, 33, 37, 38, 42, 53, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 83, [11, 38, 29, 25, 30], ⟨379, true, (152753/1000000)⟩⟩, ⟨.polynomial 84, [43, 9, 27, 41, 33], ⟨569, true, (20343/200000)⟩⟩, ⟨.polynomial 54, [29, 53, 40, 19, 28, 54, 33], ⟨479, true, (70019/500000)⟩⟩, ⟨.polynomial 58, [7, 50, 27, 31, 56, 18, 39], ⟨136, true, (12143/100000)⟩⟩, ⟨.polynomial 59, [57, 18, 26, 32, 27, 51, 40], ⟨367, true, (4719/31250)⟩⟩, ⟨.polynomial 60, [58, 18, 21, 33, 23, 52, 41], ⟨369, true, (273689/1000000)⟩⟩, ⟨.polynomial 85, [58, 15, 45, 9, 57, 47, 39], ⟨79, true, (3037/31250)⟩⟩, ⟨.polynomial 16, [45, 17, 46, 8, 5, 48, 39], ⟨567, true, (2977/25000)⟩⟩]
def state96 : List Endpoint := [⟨567, true, (2977/25000)⟩, ⟨79, true, (3037/31250)⟩, ⟨369, true, (273689/1000000)⟩, ⟨367, true, (4719/31250)⟩, ⟨136, true, (12143/100000)⟩, ⟨479, true, (70019/500000)⟩, ⟨569, true, (20343/200000)⟩, ⟨379, true, (152753/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 63, [11, 46, 49, 24, 58, 34, 38], ⟨47, true, (142119/1000000)⟩⟩, ⟨.polynomial 86, [63, 62, 16], ⟨23, true, (285773/1000000)⟩⟩, ⟨.polynomial 66, [33, 3, 9], ⟨39, true, (457907/1000000)⟩⟩, ⟨.polynomial 67, [2, 63, 30], ⟨45, true, (407637/1000000)⟩⟩, ⟨.polynomial 68, [3, 5, 9], ⟨49, true, (379341/1000000)⟩⟩, ⟨.polynomial 98, [65, 35, 5], ⟨56, true, (38101/100000)⟩⟩, ⟨.polynomial 18, [36, 7, 52], ⟨69, true, (179557/500000)⟩⟩, ⟨.polynomial 71, [22, 61, 10], ⟨237, true, (343781/1000000)⟩⟩]
def state97 : List Endpoint := [⟨237, true, (343781/1000000)⟩, ⟨69, true, (179557/500000)⟩, ⟨56, true, (38101/100000)⟩, ⟨49, true, (379341/1000000)⟩, ⟨45, true, (407637/1000000)⟩, ⟨39, true, (457907/1000000)⟩, ⟨23, true, (285773/1000000)⟩, ⟨47, true, (142119/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 90, [23, 61, 10], ⟨239, true, (233231/500000)⟩⟩, ⟨.polynomial 24, [17, 16, 42], ⟨139, true, (11409/25000)⟩⟩, ⟨.polynomial 72, [59, 15, 43], ⟨149, true, (182679/500000)⟩⟩, ⟨.polynomial 29, [9], ⟨234, true, (285773/1000000)⟩⟩, ⟨.polynomial 30, [30], ⟨134, false, (320741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [58, 28, 74, 75, 9, 27, 65], ⟨456, true, (6747/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 29, 75, 76, 13, 36, 43], ⟨467, true, (103839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [60, 30, 76, 77, 73, 25, 23], ⟨167, true, (30087/250000)⟩⟩]
def state98 : List Endpoint := [⟨167, true, (30087/250000)⟩, ⟨467, true, (103839/500000)⟩, ⟨456, true, (6747/31250)⟩, ⟨134, false, (320741/500000)⟩, ⟨234, true, (285773/1000000)⟩, ⟨149, true, (182679/500000)⟩, ⟨139, true, (11409/25000)⟩, ⟨239, true, (233231/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨167, true, (30087/250000)⟩, ⟨467, true, (103839/500000)⟩, ⟨456, true, (6747/31250)⟩, ⟨134, false, (320741/500000)⟩, ⟨234, true, (285773/1000000)⟩, ⟨149, true, (182679/500000)⟩, ⟨139, true, (11409/25000)⟩, ⟨239, true, (233231/500000)⟩, ⟨237, true, (343781/1000000)⟩, ⟨69, true, (179557/500000)⟩, ⟨56, true, (38101/100000)⟩, ⟨49, true, (379341/1000000)⟩, ⟨39, true, (457907/1000000)⟩, ⟨23, true, (285773/1000000)⟩, ⟨567, true, (2977/25000)⟩, ⟨369, true, (273689/1000000)⟩, ⟨136, true, (12143/100000)⟩, ⟨569, true, (20343/200000)⟩, ⟨14, true, (143271/1000000)⟩, ⟨148, true, (691/5000)⟩, ⟨169, true, (86397/250000)⟩, ⟨145, true, (179259/500000)⟩, ⟨289, true, (10457/25000)⟩, ⟨357, true, (20939/100000)⟩, ⟨67, true, (16893/100000)⟩, ⟨37, true, (20797/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 22, 27, 29, 32, 34, 36, 44, 46, 47, 54, 55, 58, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 76, 77, 79] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [29, 23, 42, 25, 30, 4, 28], ⟨247, false, (586467/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [28, 15, 25, 43, 41, 34, 21], ⟨179, true, (132347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [1, 3, 39, 40, 46, 20, 43], ⟨16, true, (100971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [2, 4, 40, 41, 7, 11], ⟨236, true, (12479/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,9, false⟩, [30, 35, 2, 4, 10, 19], ⟨379, true, (152889/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [31, 36, 3, 5, 26, 7, 40], ⟨457, true, (2697/15625)⟩⟩]
def state99 : List Endpoint := [⟨457, true, (2697/15625)⟩, ⟨379, true, (152889/1000000)⟩, ⟨236, true, (12479/125000)⟩, ⟨16, true, (100971/1000000)⟩, ⟨179, true, (132347/1000000)⟩, ⟨247, false, (586467/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-285773/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-457907/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-379341/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-233231/500000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-10457/25000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((320741/500000),[])]
def factor10 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-11409/25000),[])]
def factor11 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-691/5000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-182679/500000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-12479/125000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-20343/200000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-86397/250000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-100971/1000000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-12143/100000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-273689/1000000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-343781/1000000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((12928/15625),[]), (1,[3, 8])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-152889/1000000),[])]
def factor25 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-38101/100000),[])]
def factor29 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-179557/500000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor39 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor40 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation43
def terms : SignedPoly := earSupportTerms (1,0,2,3,4) true (188760121/100000000)
end CoordinateRelation43
def factor43 : Polynomial := [((-124611921/100000000),[5]), ((124611921/100000000),[0]), ((188760121/100000000),[2, 5]), ((-188760121/100000000),[0, 2])]
def factor44 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-285773/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (285773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((285773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨39, true, (457907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((457907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (379341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((379341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (233231/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((233231/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (10457/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((10457/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (320741/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((320741/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (11409/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((11409/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (691/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((691/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (182679/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((182679/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (12479/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((12479/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (20343/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((20343/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (86397/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((86397/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (100971/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((100971/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (12143/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((12143/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (273689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((273689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (343781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((343781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (2697/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((2697/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (152889/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((152889/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (38101/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((38101/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (179557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((179557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 3 4 true (3049/10000) (1069/2000) (1069/2000) (188760121/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (1069/2000) (285773/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (285773/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,3,4) true (1069/2000) (285773/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨234, true, (285773/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    have hU := hb (⟨134, false, (320741/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((320741/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨234, true, (285773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((285773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((57777/125000),(528387/1000000)), ((244657/1000000),(296223/1000000)), ((724581/1000000),(404877/500000)), ((6243/12500),(264379/500000)), ((75033/125000),(163907/200000)), ((97021/125000),(407677/500000)), ((150187/500000),(246181/500000)), ((145217/1000000),(54883/200000)), ((135649/500000),(115963/250000)), ((624559/1000000),(405199/500000)), ((187201/200000),1), ((161773/1000000),(156473/500000)), ((255713/500000),(143007/250000)), ((983229/1000000),1)]

def box0 : Box := [((189759/500000),(31657/55000)), ((187131/1000000),(19/50)), ((31/50),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((312127/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((187131/1000000),(31657/55000)), ((191101/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(189759/500000)⟩, ⟨0,1,false,(19/50)⟩, ⟨0,2,true,(31/50)⟩, ⟨1,1,true,(187131/1000000)⟩, ⟨1,5,true,(312127/500000)⟩, ⟨2,13,true,(652723/1000000)⟩, ⟨3,13,true,(191101/250000)⟩, ⟨4,12,true,(187131/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((189759/500000),(31657/55000)), ((187131/1000000),(19/50)), ((653593/1000000),(437297/500000)), ((23343/55000),(650613/1000000)), ((23343/55000),(220/251)), ((312127/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((162603/200000),1), ((134907/1000000),(11093/20000)), ((204619/1000000),(31657/55000)), ((191101/250000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(134907/1000000)⟩, ⟨6,2,true,(653593/1000000)⟩, ⟨7,10,true,(605411/1000000)⟩, ⟨8,2,false,(437297/500000)⟩, ⟨8,10,true,(162603/200000)⟩, ⟨9,3,false,(650613/1000000)⟩, ⟨10,12,true,(204619/1000000)⟩, ⟨11,11,false,(11093/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((189759/500000),(31657/55000)), ((187131/1000000),(19/50)), ((653593/1000000),(437297/500000)), ((23343/55000),(650613/1000000)), ((226063/500000),(220/251)), ((312127/500000),(430791/500000)), ((41891/200000),(293123/500000)), ((145217/1000000),(74503/125000)), ((31/251),(220/251)), ((31/251),(220/251)), ((162603/200000),1), ((134907/1000000),(11093/20000)), ((204619/1000000),(31657/55000)), ((87459/100000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(87459/100000)⟩, ⟨13,4,true,(226063/500000)⟩, ⟨13,5,false,(430791/500000)⟩, ⟨14,7,true,(145217/1000000)⟩, ⟨15,7,false,(848611/1000000)⟩, ⟨16,7,false,(74503/125000)⟩, ⟨17,6,true,(41891/200000)⟩, ⟨18,6,false,(293123/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((189759/500000),(31657/55000)), ((187131/1000000),(19/50)), ((653593/1000000),(437297/500000)), ((23343/55000),(650613/1000000)), ((226063/500000),(220/251)), ((312127/500000),(430791/500000)), ((296047/1000000),(139371/250000)), ((145217/1000000),(258201/500000)), ((4823/25000),(286089/500000)), ((62509/125000),(430791/500000)), ((162603/200000),1), ((134907/1000000),(11093/20000)), ((204619/1000000),(31657/55000)), ((87459/100000),1)]
def cutGroup3 : List Cut := [⟨18,7,false,(258201/500000)⟩, ⟨19,6,false,(139371/250000)⟩, ⟨20,9,true,(62509/125000)⟩, ⟨21,8,false,(742033/1000000)⟩, ⟨22,9,false,(430791/500000)⟩, ⟨23,8,true,(4823/25000)⟩, ⟨24,8,false,(286089/500000)⟩, ⟨25,6,true,(296047/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((380273/1000000),(31657/55000)), ((187131/1000000),(19/50)), ((653593/1000000),(437297/500000)), ((23343/55000),(650613/1000000)), ((226063/500000),(220/251)), ((312127/500000),(430791/500000)), ((296047/1000000),(246181/500000)), ((145217/1000000),(54883/200000)), ((135649/500000),(115963/250000)), ((624559/1000000),(405199/500000)), ((162603/200000),1), ((134907/1000000),(11093/20000)), ((204619/1000000),(31657/55000)), ((87459/100000),1)]
def cutGroup4 : List Cut := [⟨26,8,false,(115963/250000)⟩, ⟨27,9,true,(624559/1000000)⟩, ⟨28,7,false,(410831/1000000)⟩, ⟨29,8,true,(135649/500000)⟩, ⟨29,9,false,(405199/500000)⟩, ⟨30,0,true,(380273/1000000)⟩, ⟨30,6,false,(246181/500000)⟩, ⟨30,7,false,(54883/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((380273/1000000),(31657/55000)), ((187131/1000000),(19/50)), ((653593/1000000),(163907/200000)), ((23343/55000),(650613/1000000)), ((477171/1000000),(163907/200000)), ((312127/500000),(842339/1000000)), ((296047/1000000),(246181/500000)), ((145217/1000000),(54883/200000)), ((135649/500000),(115963/250000)), ((624559/1000000),(405199/500000)), ((162603/200000),1), ((1691/12500),(382143/1000000)), ((7177/31250),(31657/55000)), ((87459/100000),1)]
def cutGroup5 : List Cut := [⟨31,12,true,(7177/31250)⟩, ⟨32,4,false,(437297/500000)⟩, ⟨33,11,true,(1691/12500)⟩, ⟨34,2,false,(163907/200000)⟩, ⟨34,11,false,(382143/1000000)⟩, ⟨35,4,false,(163907/200000)⟩, ⟨36,4,true,(477171/1000000)⟩, ⟨36,5,false,(842339/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((380273/1000000),(109217/200000)), ((201269/1000000),(19/50)), ((653593/1000000),(163907/200000)), ((232869/500000),(650613/1000000)), ((75033/125000),(163907/200000)), ((625009/1000000),(842339/1000000)), ((296047/1000000),(246181/500000)), ((145217/1000000),(54883/200000)), ((135649/500000),(115963/250000)), ((624559/1000000),(405199/500000)), ((162603/200000),1), ((1691/12500),(382143/1000000)), ((7177/31250),(143007/250000)), ((87459/100000),1)]
def cutGroup6 : List Cut := [⟨36,12,false,(143007/250000)⟩, ⟨37,1,true,(201269/1000000)⟩, ⟨37,5,true,(625009/1000000)⟩, ⟨38,0,false,(566613/1000000)⟩, ⟨38,3,true,(464273/1000000)⟩, ⟨39,3,true,(232869/500000)⟩, ⟨40,0,false,(109217/200000)⟩, ⟨40,4,true,(75033/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((57777/125000),(528387/1000000)), ((244657/1000000),(296223/1000000)), ((724581/1000000),(163907/200000)), ((232869/500000),(650613/1000000)), ((75033/125000),(163907/200000)), ((320631/500000),(842339/1000000)), ((150187/500000),(246181/500000)), ((145217/1000000),(54883/200000)), ((135649/500000),(115963/250000)), ((624559/1000000),(405199/500000)), ((162603/200000),1), ((1691/12500),(382143/1000000)), ((7177/31250),(143007/250000)), ((87459/100000),1)]
def cutGroup7 : List Cut := [⟨41,5,true,(320631/500000)⟩, ⟨42,6,true,(150187/500000)⟩, ⟨43,2,true,(2063/3125)⟩, ⟨0,0,true,(57777/125000)⟩, ⟨0,1,false,(296223/1000000)⟩, ⟨0,2,true,(724581/1000000)⟩, ⟨1,0,false,(528387/1000000)⟩, ⟨1,1,true,(244657/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((57777/125000),(528387/1000000)), ((244657/1000000),(296223/1000000)), ((724581/1000000),(404877/500000)), ((6243/12500),(650613/1000000)), ((75033/125000),(163907/200000)), ((97021/125000),(842339/1000000)), ((150187/500000),(246181/500000)), ((145217/1000000),(54883/200000)), ((135649/500000),(115963/250000)), ((624559/1000000),(405199/500000)), ((187201/200000),1), ((161773/1000000),(156473/500000)), ((244657/1000000),(143007/250000)), ((87459/100000),1)]
def cutGroup8 : List Cut := [⟨1,5,true,(97021/125000)⟩, ⟨4,12,true,(244657/1000000)⟩, ⟨5,11,true,(161773/1000000)⟩, ⟨44,3,true,(497101/1000000)⟩, ⟨8,2,false,(404877/500000)⟩, ⟨8,3,true,(6243/12500)⟩, ⟨8,10,true,(187201/200000)⟩, ⟨8,11,false,(156473/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨9,3,false,(609839/1000000)⟩, ⟨10,12,true,(354447/1000000)⟩, ⟨12,3,false,(264379/500000)⟩, ⟨12,5,false,(407677/500000)⟩, ⟨12,12,true,(255713/500000)⟩, ⟨12,13,true,(983229/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor13.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor13 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hBEP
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
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  exact coordinate_false p hs hstate99

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmmp
