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

/-! The scalar contradiction of the BC/SH route rmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmmm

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

def facts : List SFact := [Bracket.fact (7,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (7,3,5) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,4) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (6,0,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (7,3,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 5, .central true, .central false, false, true⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb22 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,2) false) :: tb16
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(1,[26, 369]), (-1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (2,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (4,3,2,0,1) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (2,0,1,9,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (2,1,4,8,3) false (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 6 2 3 4 9
def clause : Clause := [[(-1,[234, 69]), (-1,[349, 26]), (-1,[249, 36]), (1,[239, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 9 0 4 1 7
def clause : Clause := [[(-1,[14, 679]), (-1,[147, 69]), (-1,[17, 469]), (1,[47, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.quad (2,3,8,4) [6] false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,9,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [[(1,[26, 356]), (-1,[36, 256]), (-1,[56, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(-1,[145, 679]), (1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 4 5 6
def clause : Clause := [[(-1,[45, 679]), (-1,[456, 79]), (1,[56, 479]), (-1,[46, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C23.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 3 2 0 1 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 0 1 9 3 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 4 8 3 false (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,4) false (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,1,4) false (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 4 true
              [(-1,[1, 3]), (-1,[5]), (1,[1, 5])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel),
    support_pent_clause p.domain hs (2,9,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 74, 56], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [81, 70, 80, 76, 20], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [78, 58, 76, 60, 22], ⟨346, true, (113773/1000000)⟩⟩, ⟨.polynomial 3, [78, 59, 77, 60, 23], ⟨356, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [83, 38, 65, 57, 9], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [58, 37, 56, 40, 6], ⟨127, true, (54583/500000)⟩⟩, ⟨.polynomial 6, [53, 38, 50, 41, 7], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 7, [54, 32, 48, 41, 9], ⟨146, true, (3269/15625)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (3269/15625)⟩, ⟨137, true, (137151/1000000)⟩, ⟨127, true, (54583/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨356, true, (75469/500000)⟩, ⟨346, true, (113773/1000000)⟩, ⟨13, true, (11851/125000)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [82, 57, 68, 64, 7], ⟨369, true, (69917/500000)⟩⟩, ⟨.polynomial 9, [67, 73, 56, 87, 62, 83, 19], ⟨46, true, (39731/250000)⟩⟩, ⟨.polynomial 10, [78, 45, 39, 5, 77, 2, 11], ⟨67, true, (97247/1000000)⟩⟩, ⟨.polynomial 11, [33, 49, 38, 3, 39, 46, 11], ⟨567, true, (9391/100000)⟩⟩, ⟨.polynomial 12, [1, 71, 34], ⟨69, true, (283247/1000000)⟩⟩, ⟨.polynomial 13, [69, 65, 10], ⟨234, true, (299773/1000000)⟩⟩, ⟨.polynomial 14, [70, 64, 10], ⟨235, true, (168469/500000)⟩⟩, ⟨.polynomial 15, [71, 23, 6], ⟨269, false, (104031/200000)⟩⟩]
def state1 : List Endpoint := [⟨269, false, (104031/200000)⟩, ⟨235, true, (168469/500000)⟩, ⟨234, true, (299773/1000000)⟩, ⟨69, true, (283247/1000000)⟩, ⟨567, true, (9391/100000)⟩, ⟨67, true, (97247/1000000)⟩, ⟨46, true, (39731/250000)⟩, ⟨369, true, (69917/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 56, 39], ⟨139, true, (323151/1000000)⟩⟩, ⟨.polynomial 17, [42, 1], ⟨129, true, (137139/1000000)⟩⟩, ⟨.polynomial 18, [3, 27], ⟨258, true, (19419/100000)⟩⟩, ⟨.polynomial 19, [72, 24], ⟨249, true, (185623/1000000)⟩⟩, ⟨.polynomial 20, [6], ⟨123, true, (299773/1000000)⟩⟩, ⟨.polynomial 21, [59], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 22, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 23, [], ⟨459, false, (249/1000)⟩⟩]
def state2 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (299773/1000000)⟩, ⟨249, true, (185623/1000000)⟩, ⟨258, true, (19419/100000)⟩, ⟨129, true, (137139/1000000)⟩, ⟨139, true, (323151/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 25, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 26, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, false⟩, [47, 83, 101, 105, 46, 44], ⟨56, false, (648399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,1, false⟩, [48, 84, 102, 106, 1, 44], ⟨16, false, (21509/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, false⟩, [49, 85, 103, 107, 47, 44], ⟨69, false, (602633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [50, 86, 104, 108, 107, 38], ⟨269, false, (409881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [51, 87, 105, 109, 107, 17], ⟨346, true, (118231/1000000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (118231/1000000)⟩, ⟨269, false, (409881/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨16, false, (21509/50000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [52, 88, 106, 110, 107, 17], ⟨356, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [53, 89, 107, 111, 106, 87, 81], ⟨456, true, (82423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [54, 90, 108, 112, 29, 87, 81], ⟨146, true, (247021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [55, 91, 109, 113, 105, 15, 80], ⟨469, true, (198377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [56, 92, 110, 114, 102, 17, 79], ⟨568, true, (1237/8000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [57, 93, 111, 115, 100, 31, 30], ⟨167, true, (52971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, false⟩, [58, 94, 112, 116, 12, 43, 40], ⟨169, false, (570819/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [11, 27, 28, 106, 100, 69, 64], ⟨179, true, (59839/500000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (59839/500000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨167, true, (52971/500000)⟩, ⟨568, true, (1237/8000)⟩, ⟨469, true, (198377/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨456, true, (82423/500000)⟩, ⟨356, true, (163371/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (59839/500000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨167, true, (52971/500000)⟩, ⟨568, true, (1237/8000)⟩, ⟨469, true, (198377/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨456, true, (82423/500000)⟩, ⟨356, true, (163371/1000000)⟩, ⟨346, true, (118231/1000000)⟩, ⟨269, false, (409881/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨16, false, (21509/50000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (299773/1000000)⟩, ⟨129, true, (137139/1000000)⟩, ⟨139, true, (323151/1000000)⟩, ⟨69, true, (283247/1000000)⟩, ⟨67, true, (97247/1000000)⟩, ⟨46, true, (39731/250000)⟩, ⟨14, true, (22731/200000)⟩, ⟨13, true, (11851/125000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 27, 29, 30, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 60, 61, 62, 64, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 99, 101, 102, 103, 105, 106, 107, 111, 112, 113, 114, 115, 116, 118, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 44, 73, 23, 82, 6, 54], ⟨457, true, (132791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [40, 9, 70, 73, 88, 27, 26], ⟨16, true, (19233/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [41, 10, 71, 74, 21, 72], ⟨126, true, (51023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [40, 62, 0, 75, 37, 34], ⟨156, false, (2991/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [33, 55, 57, 3, 89, 88, 30], ⟨37, true, (173337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [34, 56, 58, 4, 85, 83, 80], ⟨78, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [35, 57, 59, 5, 14, 13, 65], ⟨367, true, (54223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [36, 58, 60, 6, 23, 22], ⟨579, false, (3262/15625)⟩⟩]
def state5 : List Endpoint := [⟨579, false, (3262/15625)⟩, ⟨367, true, (54223/500000)⟩, ⟨78, true, (123053/1000000)⟩, ⟨37, true, (173337/1000000)⟩, ⟨156, false, (2991/4000)⟩, ⟨126, true, (51023/500000)⟩, ⟨16, true, (19233/200000)⟩, ⟨457, true, (132791/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [36, 8, 60, 61, 32, 6, 30], ⟨67, true, (69721/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [37, 9, 61, 62, 79, 29], ⟨127, true, (22081/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [38, 10, 62, 63, 75, 31], ⟨137, true, (7023/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,1, false⟩, [12, 55, 11, 13, 22, 25], ⟨17, false, (81617/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [13, 56, 12, 14, 74, 19, 72], ⟨357, true, (161749/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [14, 57, 13, 15, 72, 43], ⟨137, false, (413419/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 58, 14, 16, 70, 20, 68], ⟨457, true, (138367/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [16, 59, 15, 17, 65, 18, 61], ⟨578, true, (4257/31250)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (4257/31250)⟩, ⟨457, true, (138367/1000000)⟩, ⟨137, false, (413419/1000000)⟩, ⟨357, true, (161749/1000000)⟩, ⟨17, false, (81617/250000)⟩, ⟨137, true, (7023/50000)⟩, ⟨127, true, (22081/200000)⟩, ⟨67, true, (69721/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 27, [81, 56], ⟨34, true, (251633/1000000)⟩⟩, ⟨.polynomial 28, [105, 53], ⟨29, true, (116207/1000000)⟩⟩, ⟨.polynomial 29, [37, 35], ⟨128, true, (252681/1000000)⟩⟩, ⟨.polynomial 30, [14, 98, 6], ⟨35, true, (214043/500000)⟩⟩, ⟨.polynomial 31, [101, 99, 5], ⟨45, true, (324367/1000000)⟩⟩, ⟨.polynomial 31, [62, 100, 6], ⟨47, false, (458633/1000000)⟩⟩, ⟨.polynomial 32, [101, 16, 6], ⟨58, true, (352277/1000000)⟩⟩, ⟨.polynomial 33, [14, 96, 67], ⟨69, true, (162721/500000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (162721/500000)⟩, ⟨58, true, (352277/1000000)⟩, ⟨47, false, (458633/1000000)⟩, ⟨45, true, (324367/1000000)⟩, ⟨35, true, (214043/500000)⟩, ⟨128, true, (252681/1000000)⟩, ⟨29, true, (116207/1000000)⟩, ⟨34, true, (251633/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [18, 97, 67], ⟨89, true, (309053/1000000)⟩⟩, ⟨.polynomial 35, [97, 94, 33], ⟨234, true, (304231/1000000)⟩⟩, ⟨.polynomial 36, [98, 94, 33], ⟨235, true, (349371/1000000)⟩⟩, ⟨.polynomial 37, [16, 85, 27], ⟨139, true, (176569/500000)⟩⟩, ⟨.polynomial 38, [13, 81, 79], ⟨145, true, (324367/1000000)⟩⟩, ⟨.polynomial 39, [82, 81, 29], ⟨149, true, (152839/500000)⟩⟩, ⟨.polynomial 40, [81, 14, 75], ⟨158, true, (20139/62500)⟩⟩, ⟨.polynomial 41, [33, 31, 75], ⟨169, true, (15931/50000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (15931/50000)⟩, ⟨158, true, (20139/62500)⟩, ⟨149, true, (152839/500000)⟩, ⟨145, true, (324367/1000000)⟩, ⟨139, true, (176569/500000)⟩, ⟨235, true, (349371/1000000)⟩, ⟨234, true, (304231/1000000)⟩, ⟨89, true, (309053/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨169, true, (15931/50000)⟩, ⟨158, true, (20139/62500)⟩, ⟨149, true, (152839/500000)⟩, ⟨145, true, (324367/1000000)⟩, ⟨139, true, (176569/500000)⟩, ⟨235, true, (349371/1000000)⟩, ⟨234, true, (304231/1000000)⟩, ⟨89, true, (309053/1000000)⟩, ⟨69, true, (162721/500000)⟩, ⟨58, true, (352277/1000000)⟩, ⟨47, false, (458633/1000000)⟩, ⟨45, true, (324367/1000000)⟩, ⟨35, true, (214043/500000)⟩, ⟨128, true, (252681/1000000)⟩, ⟨29, true, (116207/1000000)⟩, ⟨34, true, (251633/1000000)⟩, ⟨457, true, (138367/1000000)⟩, ⟨137, false, (413419/1000000)⟩, ⟨17, false, (81617/250000)⟩, ⟨127, true, (22081/200000)⟩, ⟨67, true, (69721/500000)⟩, ⟨579, false, (3262/15625)⟩, ⟨367, true, (54223/500000)⟩, ⟨156, false, (2991/4000)⟩, ⟨126, true, (51023/500000)⟩, ⟨179, true, (59839/500000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨469, true, (198377/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨269, false, (409881/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (299773/1000000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 28, 29, 32, 33, 36, 37, 41, 42, 44, 45, 46, 49, 50, 51, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 115, 118, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [15, 74, 81, 6, 50], ⟨346, true, (29819/250000)⟩⟩, ⟨.polynomial 3, [13, 75, 82, 6, 51], ⟨356, true, (83413/500000)⟩⟩, ⟨.polynomial 42, [38, 69, 75, 70, 50], ⟨138, true, (51023/500000)⟩⟩, ⟨.polynomial 43, [18, 63, 14, 70, 45], ⟨48, true, (93067/1000000)⟩⟩, ⟨.polynomial 44, [10, 7, 76, 73, 39], ⟨245, true, (20957/100000)⟩⟩, ⟨.polynomial 45, [11, 7, 77, 71, 40], ⟨249, true, (11537/50000)⟩⟩, ⟨.polynomial 46, [89, 10, 82, 42, 49], ⟨13, true, (52747/500000)⟩⟩, ⟨.polynomial 47, [0, 65, 85, 75, 24], ⟨14, true, (23841/200000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (23841/200000)⟩, ⟨13, true, (52747/500000)⟩, ⟨249, true, (11537/50000)⟩, ⟨245, true, (20957/100000)⟩, ⟨48, true, (93067/1000000)⟩, ⟨138, true, (51023/500000)⟩, ⟨356, true, (83413/500000)⟩, ⟨346, true, (29819/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [76, 33, 12, 66, 46], ⟨137, true, (29061/200000)⟩⟩, ⟨.polynomial 8, [90, 79, 17, 83, 46], ⟨369, true, (157291/1000000)⟩⟩, ⟨.polynomial 49, [32, 89, 61, 22, 0, 90, 41], ⟨379, true, (19903/200000)⟩⟩, ⟨.polynomial 50, [17, 19, 77, 93, 5, 92, 56], ⟨46, true, (181337/1000000)⟩⟩, ⟨.polynomial 51, [81, 36, 15, 86, 77, 83, 47], ⟨256, true, (7129/62500)⟩⟩, ⟨.polynomial 52, [15, 87, 17, 84, 79, 37, 48], ⟨269, true, (21889/200000)⟩⟩, ⟨.polynomial 11, [65, 17, 68, 42, 69, 72, 52], ⟨567, true, (26837/250000)⟩⟩, ⟨.polynomial 53, [7, 66, 73, 23, 93, 42, 41], ⟨47, true, (104763/1000000)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (104763/1000000)⟩, ⟨567, true, (26837/250000)⟩, ⟨269, true, (21889/200000)⟩, ⟨256, true, (7129/62500)⟩, ⟨46, true, (181337/1000000)⟩, ⟨379, true, (19903/200000)⟩, ⟨369, true, (157291/1000000)⟩, ⟨137, true, (29061/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [85, 41, 19, 5, 84, 70, 57], ⟨479, true, (24681/250000)⟩⟩, ⟨.polynomial 55, [101, 49, 63], ⟨13, false, (62999/100000)⟩⟩, ⟨.polynomial 56, [2, 98, 34], ⟨45, true, (33613/100000)⟩⟩, ⟨.polynomial 57, [29, 37, 77], ⟨14, false, (692101/1000000)⟩⟩, ⟨.polynomial 58, [4, 95, 3], ⟨49, true, (296487/1000000)⟩⟩, ⟨.polynomial 13, [95, 92, 20], ⟨234, true, (76319/250000)⟩⟩, ⟨.polynomial 14, [96, 9, 20], ⟨235, true, (37389/100000)⟩⟩, ⟨.polynomial 15, [97, 9, 13], ⟨239, true, (44967/125000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (44967/125000)⟩, ⟨235, true, (37389/100000)⟩, ⟨234, true, (76319/250000)⟩, ⟨49, true, (296487/1000000)⟩, ⟨14, false, (692101/1000000)⟩, ⟨45, true, (33613/100000)⟩, ⟨13, false, (62999/100000)⟩, ⟨479, true, (24681/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [15, 13, 49], ⟨139, true, (182249/500000)⟩⟩, ⟨.polynomial 59, [59], ⟨248, true, (1/5)⟩⟩, ⟨.polynomial 17, [26, 55], ⟨129, true, (190959/1000000)⟩⟩, ⟨.polynomial 18, [4, 61], ⟨258, true, (70721/250000)⟩⟩, ⟨.polynomial 60, [4, 62], ⟨289, true, (10887/40000)⟩⟩, ⟨.polynomial 20, [7], ⟨123, true, (76319/250000)⟩⟩, ⟨.polynomial 21, [33], ⟨134, false, (675633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,1, false⟩, [81, 105, 112, 113, 63, 13], ⟨16, false, (82611/200000)⟩⟩]
def state12 : List Endpoint := [⟨16, false, (82611/200000)⟩, ⟨134, false, (675633/1000000)⟩, ⟨123, true, (76319/250000)⟩, ⟨289, true, (10887/40000)⟩, ⟨258, true, (70721/250000)⟩, ⟨129, true, (190959/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨139, true, (182249/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [82, 106, 113, 114, 46, 77], ⟨269, false, (202451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [83, 107, 114, 115, 48, 11], ⟨346, true, (119501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [84, 108, 115, 116, 46, 11], ⟨356, true, (172087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [85, 109, 116, 117, 16, 30, 104], ⟨456, true, (93799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [86, 110, 117, 118, 28, 108, 104], ⟨146, true, (250189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [87, 111, 118, 119, 16, 31, 103], ⟨469, true, (21181/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [88, 112, 119, 120, 47, 10, 102], ⟨568, true, (9469/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [89, 113, 120, 121, 117, 58, 30], ⟨167, true, (53979/500000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (53979/500000)⟩, ⟨568, true, (9469/50000)⟩, ⟨469, true, (21181/100000)⟩, ⟨146, true, (250189/1000000)⟩, ⟨456, true, (93799/500000)⟩, ⟨356, true, (172087/1000000)⟩, ⟨346, true, (119501/1000000)⟩, ⟨269, false, (202451/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (53979/500000)⟩, ⟨568, true, (9469/50000)⟩, ⟨469, true, (21181/100000)⟩, ⟨146, true, (250189/1000000)⟩, ⟨456, true, (93799/500000)⟩, ⟨356, true, (172087/1000000)⟩, ⟨346, true, (119501/1000000)⟩, ⟨269, false, (202451/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨134, false, (675633/1000000)⟩, ⟨123, true, (76319/250000)⟩, ⟨289, true, (10887/40000)⟩, ⟨129, true, (190959/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨139, true, (182249/500000)⟩, ⟨239, true, (44967/125000)⟩, ⟨14, false, (692101/1000000)⟩, ⟨45, true, (33613/100000)⟩, ⟨479, true, (24681/250000)⟩, ⟨47, true, (104763/1000000)⟩, ⟨567, true, (26837/250000)⟩, ⟨269, true, (21889/200000)⟩, ⟨256, true, (7129/62500)⟩, ⟨46, true, (181337/1000000)⟩, ⟨379, true, (19903/200000)⟩, ⟨14, true, (23841/200000)⟩, ⟨13, true, (52747/500000)⟩, ⟨48, true, (93067/1000000)⟩, ⟨138, true, (51023/500000)⟩, ⟨169, true, (15931/50000)⟩, ⟨158, true, (20139/62500)⟩, ⟨145, true, (324367/1000000)⟩, ⟨89, true, (309053/1000000)⟩, ⟨69, true, (162721/500000)⟩, ⟨58, true, (352277/1000000)⟩, ⟨35, true, (214043/500000)⟩, ⟨128, true, (252681/1000000)⟩, ⟨34, true, (251633/1000000)⟩, ⟨67, true, (69721/500000)⟩, ⟨579, false, (3262/15625)⟩, ⟨156, false, (2991/4000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 33, 36, 37, 40, 41, 43, 47, 48, 49, 52, 53, 55, 60, 61, 63, 66, 70, 71, 73, 74, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [57, 80, 87, 88, 83, 36, 28], ⟨168, true, (25841/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [58, 81, 88, 89, 33, 12, 69], ⟨689, true, (177807/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [45, 22, 40, 88, 84, 65, 31], ⟨179, true, (1567/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [45, 61, 84, 41, 11, 47], ⟨17, false, (311351/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [46, 62, 85, 42, 21, 8, 70], ⟨457, true, (145119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 11, 82, 85, 94, 31, 30], ⟨16, true, (98453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [61, 12, 83, 86, 16, 84], ⟨126, true, (51411/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [61, 12, 29, 87, 20, 81, 74], ⟨468, true, (117453/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (117453/1000000)⟩, ⟨126, true, (51411/500000)⟩, ⟨16, true, (98453/1000000)⟩, ⟨457, true, (145119/1000000)⟩, ⟨17, false, (311351/1000000)⟩, ⟨179, true, (1567/12500)⟩, ⟨689, true, (177807/1000000)⟩, ⟨168, true, (25841/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 72, 73, 3, 45, 43, 34], ⟨37, true, (181229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 73, 74, 4, 36, 43, 92], ⟨78, true, (134903/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 74, 75, 5, 16, 15, 79], ⟨367, true, (5503/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [59, 75, 76, 6, 3, 12, 10], ⟨678, true, (132037/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [59, 9, 30, 77, 35, 6, 45], ⟨67, true, (7659/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [60, 10, 31, 78, 91, 25], ⟨127, true, (123291/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [61, 11, 32, 79, 89, 28], ⟨137, true, (151331/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [56, 73, 12, 15, 87, 20, 85], ⟨357, true, (41091/250000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (41091/250000)⟩, ⟨137, true, (151331/1000000)⟩, ⟨127, true, (123291/1000000)⟩, ⟨67, true, (7659/50000)⟩, ⟨678, true, (132037/1000000)⟩, ⟨367, true, (5503/50000)⟩, ⟨78, true, (134903/1000000)⟩, ⟨37, true, (181229/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [57, 74, 13, 16, 85, 65], ⟨137, false, (649/1600)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [58, 75, 14, 17, 48, 21, 83], ⟨457, true, (15147/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [59, 76, 15, 18, 48, 19, 78], ⟨578, true, (18939/125000)⟩⟩, ⟨.polynomial 27, [94, 35], ⟨34, true, (53121/200000)⟩⟩, ⟨.polynomial 29, [30, 65], ⟨128, true, (6433/25000)⟩⟩, ⟨.polynomial 30, [12, 107, 5], ⟨35, true, (438593/1000000)⟩⟩, ⟨.polynomial 31, [41, 108, 4], ⟨45, true, (349233/1000000)⟩⟩, ⟨.polynomial 31, [79, 109, 5], ⟨47, false, (44553/100000)⟩⟩]
def state16 : List Endpoint := [⟨47, false, (44553/100000)⟩, ⟨45, true, (349233/1000000)⟩, ⟨35, true, (438593/1000000)⟩, ⟨128, true, (6433/25000)⟩, ⟨34, true, (53121/200000)⟩, ⟨578, true, (18939/125000)⟩, ⟨457, true, (15147/100000)⟩, ⟨137, false, (649/1600)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [110, 11, 44], ⟨56, true, (44191/125000)⟩⟩, ⟨.polynomial 32, [111, 15, 6], ⟨58, true, (75883/200000)⟩⟩, ⟨.polynomial 33, [13, 107, 84], ⟨69, true, (16959/50000)⟩⟩, ⟨.polynomial 35, [107, 104, 33], ⟨234, true, (305501/1000000)⟩⟩, ⟨.polynomial 37, [13, 52, 25], ⟨139, true, (188103/500000)⟩⟩, ⟨.polynomial 38, [11, 94, 93], ⟨145, true, (33747/100000)⟩⟩, ⟨.polynomial 39, [95, 48, 27], ⟨149, true, (79271/250000)⟩⟩, ⟨.polynomial 40, [95, 12, 90], ⟨158, true, (42189/125000)⟩⟩]
def state17 : List Endpoint := [⟨158, true, (42189/125000)⟩, ⟨149, true, (79271/250000)⟩, ⟨145, true, (33747/100000)⟩, ⟨139, true, (188103/500000)⟩, ⟨234, true, (305501/1000000)⟩, ⟨69, true, (16959/50000)⟩, ⟨58, true, (75883/200000)⟩, ⟨56, true, (44191/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨158, true, (42189/125000)⟩, ⟨149, true, (79271/250000)⟩, ⟨145, true, (33747/100000)⟩, ⟨139, true, (188103/500000)⟩, ⟨234, true, (305501/1000000)⟩, ⟨69, true, (16959/50000)⟩, ⟨58, true, (75883/200000)⟩, ⟨56, true, (44191/125000)⟩, ⟨47, false, (44553/100000)⟩, ⟨45, true, (349233/1000000)⟩, ⟨35, true, (438593/1000000)⟩, ⟨128, true, (6433/25000)⟩, ⟨34, true, (53121/200000)⟩, ⟨457, true, (15147/100000)⟩, ⟨137, false, (649/1600)⟩, ⟨127, true, (123291/1000000)⟩, ⟨67, true, (7659/50000)⟩, ⟨678, true, (132037/1000000)⟩, ⟨367, true, (5503/50000)⟩, ⟨78, true, (134903/1000000)⟩, ⟨126, true, (51411/500000)⟩, ⟨17, false, (311351/1000000)⟩, ⟨179, true, (1567/12500)⟩, ⟨689, true, (177807/1000000)⟩, ⟨167, true, (53979/500000)⟩, ⟨469, true, (21181/100000)⟩, ⟨146, true, (250189/1000000)⟩, ⟨456, true, (93799/500000)⟩, ⟨269, false, (202451/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨134, false, (675633/1000000)⟩, ⟨123, true, (76319/250000)⟩, ⟨129, true, (190959/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨239, true, (44967/125000)⟩, ⟨269, true, (21889/200000)⟩, ⟨256, true, (7129/62500)⟩, ⟨579, false, (3262/15625)⟩, ⟨156, false, (2991/4000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 22, 25, 28, 29, 30, 32, 34, 35, 36, 39, 40, 41, 42, 44, 45, 47, 53, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [24, 22, 55], ⟨169, true, (163159/500000)⟩⟩, ⟨.polynomial 62, [88, 76, 87, 5, 52], ⟨24, true, (3476/15625)⟩⟩, ⟨.polynomial 63, [89, 34, 88, 36, 53], ⟨29, true, (26283/200000)⟩⟩, ⟨.polynomial 2, [15, 80, 87, 7, 57], ⟨346, true, (122547/1000000)⟩⟩, ⟨.polynomial 42, [35, 75, 80, 76, 56], ⟨138, true, (51411/500000)⟩⟩, ⟨.polynomial 64, [3, 69, 14, 38, 54], ⟨48, true, (131211/1000000)⟩⟩, ⟨.polynomial 44, [10, 8, 81, 79, 36], ⟨245, true, (230177/1000000)⟩⟩, ⟨.polynomial 45, [11, 8, 82, 77, 37], ⟨249, true, (125983/500000)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (125983/500000)⟩, ⟨245, true, (230177/1000000)⟩, ⟨48, true, (131211/1000000)⟩, ⟨138, true, (51411/500000)⟩, ⟨346, true, (122547/1000000)⟩, ⟨29, true, (26283/200000)⟩, ⟨24, true, (3476/15625)⟩, ⟨169, true, (163159/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [94, 11, 87, 39, 56], ⟨13, true, (11011/100000)⟩⟩, ⟨.polynomial 47, [0, 71, 90, 81, 23], ⟨14, true, (61277/500000)⟩⟩, ⟨.polynomial 48, [82, 32, 13, 72, 55], ⟨137, true, (76611/500000)⟩⟩, ⟨.polynomial 65, [95, 47, 18, 88, 55], ⟨356, true, (175767/1000000)⟩⟩, ⟨.polynomial 8, [96, 47, 17, 89, 56], ⟨369, true, (168637/1000000)⟩⟩, ⟨.polynomial 49, [31, 95, 68, 23, 0, 96, 54], ⟨379, true, (102881/1000000)⟩⟩, ⟨.polynomial 66, [31, 96, 37, 97, 69, 20, 55], ⟨789, true, (4943/50000)⟩⟩, ⟨.polynomial 50, [19, 20, 85, 100, 7, 99, 65], ⟨46, true, (190081/1000000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (190081/1000000)⟩, ⟨789, true, (4943/50000)⟩, ⟨379, true, (102881/1000000)⟩, ⟨369, true, (168637/1000000)⟩, ⟨356, true, (175767/1000000)⟩, ⟨137, true, (76611/500000)⟩, ⟨14, true, (61277/500000)⟩, ⟨13, true, (11011/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [89, 36, 18, 93, 85, 90, 46], ⟨256, true, (30917/250000)⟩⟩, ⟨.polynomial 52, [18, 94, 20, 91, 87, 37, 47], ⟨269, true, (60869/500000)⟩⟩, ⟨.polynomial 11, [73, 20, 76, 44, 77, 80, 63], ⟨567, true, (109977/1000000)⟩⟩, ⟨.polynomial 53, [9, 74, 81, 24, 100, 44, 58], ⟨47, true, (13717/125000)⟩⟩, ⟨.polynomial 67, [22, 75, 46, 78, 47, 42, 58], ⟨479, true, (104539/1000000)⟩⟩, ⟨.polynomial 56, [1, 104, 34], ⟨45, true, (177103/500000)⟩⟩, ⟨.polynomial 57, [30, 43, 84], ⟨14, false, (663881/1000000)⟩⟩, ⟨.polynomial 58, [3, 101, 2], ⟨49, true, (12291/40000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (12291/40000)⟩, ⟨14, false, (663881/1000000)⟩, ⟨45, true, (177103/500000)⟩, ⟨479, true, (104539/1000000)⟩, ⟨47, true, (13717/125000)⟩, ⟨567, true, (109977/1000000)⟩, ⟨269, true, (60869/500000)⟩, ⟨256, true, (30917/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 68, [43, 102, 9], ⟨89, true, (326763/1000000)⟩⟩, ⟨.polynomial 13, [102, 99, 21], ⟨234, true, (308547/1000000)⟩⟩, ⟨.polynomial 14, [103, 9, 14], ⟨235, true, (78487/200000)⟩⟩, ⟨.polynomial 15, [104, 9, 14], ⟨239, true, (3067/8000)⟩⟩, ⟨.polynomial 16, [17, 14, 50], ⟨139, true, (381463/1000000)⟩⟩, ⟨.polynomial 17, [28, 57], ⟨129, true, (197161/1000000)⟩⟩, ⟨.polynomial 18, [3, 73], ⟨258, true, (59383/200000)⟩⟩, ⟨.polynomial 60, [3, 74], ⟨289, true, (14503/50000)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (14503/50000)⟩, ⟨258, true, (59383/200000)⟩, ⟨129, true, (197161/1000000)⟩, ⟨139, true, (381463/1000000)⟩, ⟨239, true, (3067/8000)⟩, ⟨235, true, (78487/200000)⟩, ⟨234, true, (308547/1000000)⟩, ⟨89, true, (326763/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [6], ⟨123, true, (308547/1000000)⟩⟩, ⟨.polynomial 21, [35], ⟨134, false, (66253/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [88, 111, 118, 119, 31, 84], ⟨269, false, (200819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [89, 112, 119, 120, 47, 9], ⟨346, true, (123201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [90, 113, 120, 121, 46, 9], ⟨356, true, (178321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [91, 114, 121, 122, 15, 30, 110], ⟨456, true, (97949/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [92, 115, 122, 123, 28, 113, 110], ⟨146, true, (252101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [93, 116, 123, 124, 33, 72, 110], ⟨468, true, (124159/1000000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (124159/1000000)⟩, ⟨146, true, (252101/1000000)⟩, ⟨456, true, (97949/500000)⟩, ⟨356, true, (178321/1000000)⟩, ⟨346, true, (123201/1000000)⟩, ⟨269, false, (200819/500000)⟩, ⟨134, false, (66253/100000)⟩, ⟨123, true, (308547/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨468, true, (124159/1000000)⟩, ⟨146, true, (252101/1000000)⟩, ⟨456, true, (97949/500000)⟩, ⟨356, true, (178321/1000000)⟩, ⟨346, true, (123201/1000000)⟩, ⟨269, false, (200819/500000)⟩, ⟨134, false, (66253/100000)⟩, ⟨123, true, (308547/1000000)⟩, ⟨289, true, (14503/50000)⟩, ⟨258, true, (59383/200000)⟩, ⟨129, true, (197161/1000000)⟩, ⟨139, true, (381463/1000000)⟩, ⟨239, true, (3067/8000)⟩, ⟨89, true, (326763/1000000)⟩, ⟨49, true, (12291/40000)⟩, ⟨14, false, (663881/1000000)⟩, ⟨479, true, (104539/1000000)⟩, ⟨47, true, (13717/125000)⟩, ⟨567, true, (109977/1000000)⟩, ⟨269, true, (60869/500000)⟩, ⟨256, true, (30917/250000)⟩, ⟨46, true, (190081/1000000)⟩, ⟨789, true, (4943/50000)⟩, ⟨379, true, (102881/1000000)⟩, ⟨369, true, (168637/1000000)⟩, ⟨137, true, (76611/500000)⟩, ⟨14, true, (61277/500000)⟩, ⟨13, true, (11011/100000)⟩, ⟨249, true, (125983/500000)⟩, ⟨48, true, (131211/1000000)⟩, ⟨138, true, (51411/500000)⟩, ⟨169, true, (163159/500000)⟩, ⟨158, true, (42189/125000)⟩, ⟨145, true, (33747/100000)⟩, ⟨69, true, (16959/50000)⟩, ⟨58, true, (75883/200000)⟩, ⟨35, true, (438593/1000000)⟩, ⟨128, true, (6433/25000)⟩, ⟨34, true, (53121/200000)⟩, ⟨457, true, (15147/100000)⟩, ⟨127, true, (123291/1000000)⟩, ⟨67, true, (7659/50000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 39, 40, 42, 45, 46, 50, 51, 52, 53, 55, 56, 69, 73, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [60, 83, 90, 91, 14, 28, 76], ⟨469, true, (5467/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [61, 84, 91, 92, 36, 10, 75], ⟨568, true, (99107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [62, 85, 92, 93, 89, 42, 27], ⟨167, true, (56211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [63, 86, 93, 94, 89, 40, 33], ⟨168, true, (130367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [64, 87, 94, 95, 17, 12, 75], ⟨689, true, (37089/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 23, 46, 94, 90, 71, 36], ⟨179, true, (1976/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [52, 67, 90, 47, 48, 54], ⟨17, false, (307611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 11, 87, 90, 99, 34, 33], ⟨16, true, (3983/40000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (3983/40000)⟩, ⟨17, false, (307611/1000000)⟩, ⟨179, true, (1976/15625)⟩, ⟨689, true, (37089/200000)⟩, ⟨168, true, (130367/1000000)⟩, ⟨167, true, (56211/500000)⟩, ⟨568, true, (99107/500000)⟩, ⟨469, true, (5467/25000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [66, 12, 88, 91, 15, 89], ⟨126, true, (103283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 76, 77, 48, 47, 45, 36], ⟨37, true, (188309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [62, 77, 78, 49, 39, 45, 96], ⟨78, true, (145451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [63, 78, 79, 50, 11, 9, 7], ⟨678, true, (68879/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 6, 28, 80, 33, 4, 46], ⟨67, true, (79087/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [64, 7, 29, 81, 94, 23], ⟨127, true, (125107/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [65, 8, 30, 82, 92, 25], ⟨137, true, (77443/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [66, 9, 31, 83, 19, 87, 39], ⟨367, true, (6991/62500)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (6991/62500)⟩, ⟨137, true, (77443/500000)⟩, ⟨127, true, (125107/1000000)⟩, ⟨67, true, (79087/500000)⟩, ⟨678, true, (68879/500000)⟩, ⟨78, true, (145451/1000000)⟩, ⟨37, true, (188309/1000000)⟩, ⟨126, true, (103283/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [61, 77, 10, 13, 91, 19, 89], ⟨357, true, (82949/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [62, 78, 11, 14, 89, 70], ⟨137, false, (404111/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [63, 79, 12, 15, 51, 20, 87], ⟨457, true, (77813/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [64, 80, 13, 16, 51, 17, 82], ⟨578, true, (78073/500000)⟩⟩, ⟨.polynomial 27, [98, 35], ⟨34, true, (3401/12500)⟩⟩, ⟨.polynomial 29, [28, 70], ⟨128, true, (260077/1000000)⟩⟩, ⟨.polynomial 30, [12, 111, 5], ⟨35, true, (447207/1000000)⟩⟩, ⟨.polynomial 31, [40, 112, 4], ⟨45, true, (179181/500000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (179181/500000)⟩, ⟨35, true, (447207/1000000)⟩, ⟨128, true, (260077/1000000)⟩, ⟨34, true, (3401/12500)⟩, ⟨578, true, (78073/500000)⟩, ⟨457, true, (77813/500000)⟩, ⟨137, false, (404111/1000000)⟩, ⟨357, true, (82949/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨45, true, (179181/500000)⟩, ⟨35, true, (447207/1000000)⟩, ⟨128, true, (260077/1000000)⟩, ⟨34, true, (3401/12500)⟩, ⟨578, true, (78073/500000)⟩, ⟨457, true, (77813/500000)⟩, ⟨137, false, (404111/1000000)⟩, ⟨367, true, (6991/62500)⟩, ⟨137, true, (77443/500000)⟩, ⟨127, true, (125107/1000000)⟩, ⟨67, true, (79087/500000)⟩, ⟨678, true, (68879/500000)⟩, ⟨78, true, (145451/1000000)⟩, ⟨126, true, (103283/1000000)⟩, ⟨17, false, (307611/1000000)⟩, ⟨179, true, (1976/15625)⟩, ⟨689, true, (37089/200000)⟩, ⟨167, true, (56211/500000)⟩, ⟨469, true, (5467/25000)⟩, ⟨146, true, (252101/1000000)⟩, ⟨456, true, (97949/500000)⟩, ⟨346, true, (123201/1000000)⟩, ⟨269, false, (200819/500000)⟩, ⟨134, false, (66253/100000)⟩, ⟨123, true, (308547/1000000)⟩, ⟨129, true, (197161/1000000)⟩, ⟨239, true, (3067/8000)⟩, ⟨479, true, (104539/1000000)⟩, ⟨567, true, (109977/1000000)⟩, ⟨269, true, (60869/500000)⟩, ⟨256, true, (30917/250000)⟩, ⟨789, true, (4943/50000)⟩, ⟨379, true, (102881/1000000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 23, 25, 26, 28, 29, 30, 31, 34, 36, 40, 42, 43, 44, 46, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [50, 79, 5], ⟨47, false, (220687/500000)⟩⟩, ⟨.polynomial 61, [80, 11, 29], ⟨56, true, (361151/1000000)⟩⟩, ⟨.polynomial 32, [81, 14, 6], ⟨58, true, (394597/1000000)⟩⟩, ⟨.polynomial 33, [13, 78, 55], ⟨69, true, (172087/500000)⟩⟩, ⟨.polynomial 35, [78, 75, 25], ⟨234, true, (309201/1000000)⟩⟩, ⟨.polynomial 37, [13, 37, 20], ⟨139, true, (384231/1000000)⟩⟩, ⟨.polynomial 38, [11, 65, 64], ⟨145, true, (170813/500000)⟩⟩, ⟨.polynomial 39, [66, 34, 22], ⟨149, true, (324003/1000000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (324003/1000000)⟩, ⟨145, true, (170813/500000)⟩, ⟨139, true, (384231/1000000)⟩, ⟨234, true, (309201/1000000)⟩, ⟨69, true, (172087/500000)⟩, ⟨58, true, (394597/1000000)⟩, ⟨56, true, (361151/1000000)⟩, ⟨47, false, (220687/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [66, 12, 61], ⟨158, true, (171073/500000)⟩⟩, ⟨.polynomial 41, [26, 24, 61], ⟨169, true, (165943/500000)⟩⟩, ⟨.polynomial 69, [63, 25, 41], ⟨189, true, (79581/250000)⟩⟩, ⟨.polynomial 62, [94, 83, 93, 6, 59], ⟨24, true, (44597/200000)⟩⟩, ⟨.polynomial 63, [95, 37, 94, 38, 60], ⟨29, true, (17171/125000)⟩⟩, ⟨.polynomial 2, [16, 87, 93, 8, 64], ⟨346, true, (12473/100000)⟩⟩, ⟨.polynomial 42, [38, 82, 87, 83, 63], ⟨138, true, (103283/1000000)⟩⟩, ⟨.polynomial 64, [3, 76, 15, 49, 61], ⟨48, true, (133927/1000000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (133927/1000000)⟩, ⟨138, true, (103283/1000000)⟩, ⟨346, true, (12473/100000)⟩, ⟨29, true, (17171/125000)⟩, ⟨24, true, (44597/200000)⟩, ⟨189, true, (79581/250000)⟩, ⟨169, true, (165943/500000)⟩, ⟨158, true, (171073/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [11, 9, 88, 86, 39], ⟨245, true, (119277/500000)⟩⟩, ⟨.polynomial 45, [12, 9, 89, 84, 40], ⟨249, true, (261949/1000000)⟩⟩, ⟨.polynomial 46, [100, 12, 94, 42, 63], ⟨13, true, (1749/15625)⟩⟩, ⟨.polynomial 70, [101, 8, 95, 21, 64], ⟨18, true, (18691/200000)⟩⟩, ⟨.polynomial 47, [1, 79, 97, 89, 26], ⟨14, true, (123433/1000000)⟩⟩, ⟨.polynomial 48, [90, 36, 15, 80, 63], ⟨137, true, (155333/1000000)⟩⟩, ⟨.polynomial 65, [102, 52, 20, 96, 63], ⟨356, true, (91121/500000)⟩⟩, ⟨.polynomial 8, [103, 52, 19, 97, 64], ⟨369, true, (35027/200000)⟩⟩]
def state28 : List Endpoint := [⟨369, true, (35027/200000)⟩, ⟨356, true, (91121/500000)⟩, ⟨137, true, (155333/1000000)⟩, ⟨14, true, (123433/1000000)⟩, ⟨18, true, (18691/200000)⟩, ⟨13, true, (1749/15625)⟩, ⟨249, true, (261949/1000000)⟩, ⟨245, true, (119277/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [31, 102, 76, 25, 0, 103, 62], ⟨379, true, (52653/500000)⟩⟩, ⟨.polynomial 66, [36, 103, 41, 104, 77, 22, 63], ⟨789, true, (51477/500000)⟩⟩, ⟨.polynomial 50, [21, 22, 93, 107, 8, 106, 73], ⟨46, true, (195031/1000000)⟩⟩, ⟨.polynomial 51, [97, 40, 20, 101, 93, 98, 50], ⟨256, true, (126783/1000000)⟩⟩, ⟨.polynomial 52, [20, 102, 22, 99, 95, 41, 51], ⟨269, true, (126363/1000000)⟩⟩, ⟨.polynomial 11, [81, 22, 84, 48, 85, 88, 71], ⟨567, true, (55479/500000)⟩⟩, ⟨.polynomial 53, [9, 82, 89, 26, 107, 48, 66], ⟨47, true, (27953/250000)⟩⟩, ⟨.polynomial 71, [31, 83, 51, 106, 4, 86, 69], ⟨479, true, (10747/100000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (10747/100000)⟩, ⟨47, true, (27953/250000)⟩, ⟨567, true, (55479/500000)⟩, ⟨269, true, (126363/1000000)⟩, ⟨256, true, (126783/1000000)⟩, ⟨46, true, (195031/1000000)⟩, ⟨789, true, (51477/500000)⟩, ⟨379, true, (52653/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [1, 111, 37], ⟨45, true, (180219/500000)⟩⟩, ⟨.polynomial 57, [32, 47, 92], ⟨14, false, (131197/200000)⟩⟩, ⟨.polynomial 58, [3, 109, 2], ⟨49, true, (156141/500000)⟩⟩, ⟨.polynomial 68, [47, 110, 9], ⟨89, true, (68281/200000)⟩⟩, ⟨.polynomial 13, [110, 107, 22], ⟨234, true, (31073/100000)⟩⟩, ⟨.polynomial 14, [111, 9, 14], ⟨235, true, (16081/40000)⟩⟩, ⟨.polynomial 15, [112, 9, 14], ⟨239, true, (197249/500000)⟩⟩, ⟨.polynomial 16, [17, 14, 54], ⟨139, true, (387103/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (387103/1000000)⟩, ⟨239, true, (197249/500000)⟩, ⟨235, true, (16081/40000)⟩, ⟨234, true, (31073/100000)⟩, ⟨89, true, (68281/200000)⟩, ⟨49, true, (156141/500000)⟩, ⟨14, false, (131197/200000)⟩, ⟨45, true, (180219/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨139, true, (387103/1000000)⟩, ⟨239, true, (197249/500000)⟩, ⟨235, true, (16081/40000)⟩, ⟨234, true, (31073/100000)⟩, ⟨89, true, (68281/200000)⟩, ⟨49, true, (156141/500000)⟩, ⟨14, false, (131197/200000)⟩, ⟨45, true, (180219/500000)⟩, ⟨479, true, (10747/100000)⟩, ⟨47, true, (27953/250000)⟩, ⟨567, true, (55479/500000)⟩, ⟨269, true, (126363/1000000)⟩, ⟨256, true, (126783/1000000)⟩, ⟨46, true, (195031/1000000)⟩, ⟨789, true, (51477/500000)⟩, ⟨379, true, (52653/500000)⟩, ⟨369, true, (35027/200000)⟩, ⟨356, true, (91121/500000)⟩, ⟨137, true, (155333/1000000)⟩, ⟨14, true, (123433/1000000)⟩, ⟨18, true, (18691/200000)⟩, ⟨13, true, (1749/15625)⟩, ⟨249, true, (261949/1000000)⟩, ⟨245, true, (119277/500000)⟩, ⟨48, true, (133927/1000000)⟩, ⟨138, true, (103283/1000000)⟩, ⟨29, true, (17171/125000)⟩, ⟨169, true, (165943/500000)⟩, ⟨158, true, (171073/500000)⟩, ⟨145, true, (170813/500000)⟩, ⟨69, true, (172087/500000)⟩, ⟨58, true, (394597/1000000)⟩, ⟨35, true, (447207/1000000)⟩, ⟨128, true, (260077/1000000)⟩, ⟨34, true, (3401/12500)⟩, ⟨457, true, (77813/500000)⟩, ⟨127, true, (125107/1000000)⟩, ⟨67, true, (79087/500000)⟩, ⟨269, false, (200819/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 33, 36, 37, 41, 42, 43, 45, 49, 50, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [27, 38], ⟨129, true, (12599/62500)⟩⟩, ⟨.polynomial 18, [3, 47], ⟨258, true, (304171/1000000)⟩⟩, ⟨.polynomial 60, [3, 48], ⟨289, true, (74619/250000)⟩⟩, ⟨.polynomial 20, [6], ⟨123, true, (31073/100000)⟩⟩, ⟨.polynomial 21, [33], ⟨134, false, (329187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [62, 85, 91, 92, 31, 58], ⟨269, false, (400361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [63, 86, 92, 93, 40, 9], ⟨346, true, (62529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [64, 87, 93, 94, 14, 30, 83], ⟨456, true, (199033/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (199033/1000000)⟩, ⟨346, true, (62529/500000)⟩, ⟨269, false, (400361/1000000)⟩, ⟨134, false, (329187/500000)⟩, ⟨123, true, (31073/100000)⟩, ⟨289, true, (74619/250000)⟩, ⟨258, true, (304171/1000000)⟩, ⟨129, true, (12599/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [65, 88, 94, 95, 27, 86, 83], ⟨146, true, (252603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [66, 89, 95, 96, 33, 49, 83], ⟨468, true, (62371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [67, 90, 96, 97, 15, 32, 83], ⟨469, true, (27737/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [68, 91, 97, 98, 42, 9, 82], ⟨568, true, (203029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [69, 92, 98, 99, 95, 48, 30], ⟨167, true, (7079/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [70, 93, 99, 100, 33, 46, 38], ⟨168, true, (131317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [71, 94, 100, 101, 18, 11, 82], ⟨689, true, (190393/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [59, 25, 52, 100, 97, 78, 42], ⟨179, true, (127263/1000000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (127263/1000000)⟩, ⟨689, true, (190393/1000000)⟩, ⟨168, true, (131317/1000000)⟩, ⟨167, true, (7079/62500)⟩, ⟨568, true, (203029/1000000)⟩, ⟨469, true, (27737/125000)⟩, ⟨468, true, (62371/500000)⟩, ⟨146, true, (252603/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [59, 74, 97, 53, 55, 61], ⟨17, false, (76563/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [72, 10, 94, 97, 105, 38, 36], ⟨16, true, (24989/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [73, 11, 95, 98, 14, 96], ⟨126, true, (10359/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 83, 84, 54, 53, 51, 40], ⟨37, true, (95991/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [69, 84, 85, 55, 44, 51, 40], ⟨78, true, (148651/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 85, 86, 56, 11, 9, 7], ⟨678, true, (139169/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [70, 6, 30, 87, 35, 4, 52], ⟨67, true, (160437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [71, 7, 31, 88, 101, 22], ⟨127, true, (126411/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (126411/1000000)⟩, ⟨67, true, (160437/1000000)⟩, ⟨678, true, (139169/1000000)⟩, ⟨78, true, (148651/1000000)⟩, ⟨37, true, (95991/500000)⟩, ⟨126, true, (10359/100000)⟩, ⟨16, true, (24989/250000)⟩, ⟨17, false, (76563/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [72, 8, 32, 89, 99, 24], ⟨137, true, (78193/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [73, 9, 33, 90, 18, 94, 41], ⟨367, true, (113359/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [68, 84, 10, 13, 98, 43, 96], ⟨357, true, (41723/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [69, 85, 11, 14, 96, 77], ⟨137, false, (80603/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [70, 86, 12, 15, 57, 20, 94], ⟨457, true, (78573/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [71, 87, 13, 16, 57, 17, 89], ⟨578, true, (79061/500000)⟩⟩, ⟨.polynomial 27, [105, 36], ⟨34, true, (68473/250000)⟩⟩, ⟨.polynomial 29, [27, 77], ⟨128, true, (261917/1000000)⟩⟩]
def state34 : List Endpoint := [⟨128, true, (261917/1000000)⟩, ⟨34, true, (68473/250000)⟩, ⟨578, true, (79061/500000)⟩, ⟨457, true, (78573/500000)⟩, ⟨137, false, (80603/200000)⟩, ⟨357, true, (41723/250000)⟩, ⟨367, true, (113359/1000000)⟩, ⟨137, true, (78193/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨128, true, (261917/1000000)⟩, ⟨34, true, (68473/250000)⟩, ⟨578, true, (79061/500000)⟩, ⟨457, true, (78573/500000)⟩, ⟨137, false, (80603/200000)⟩, ⟨357, true, (41723/250000)⟩, ⟨367, true, (113359/1000000)⟩, ⟨137, true, (78193/500000)⟩, ⟨127, true, (126411/1000000)⟩, ⟨67, true, (160437/1000000)⟩, ⟨678, true, (139169/1000000)⟩, ⟨78, true, (148651/1000000)⟩, ⟨37, true, (95991/500000)⟩, ⟨126, true, (10359/100000)⟩, ⟨17, false, (76563/250000)⟩, ⟨179, true, (127263/1000000)⟩, ⟨689, true, (190393/1000000)⟩, ⟨167, true, (7079/62500)⟩, ⟨469, true, (27737/125000)⟩, ⟨146, true, (252603/1000000)⟩, ⟨456, true, (199033/1000000)⟩, ⟨346, true, (62529/500000)⟩, ⟨269, false, (400361/1000000)⟩, ⟨134, false, (329187/500000)⟩, ⟨123, true, (31073/100000)⟩, ⟨129, true, (12599/62500)⟩, ⟨239, true, (197249/500000)⟩, ⟨479, true, (10747/100000)⟩, ⟨47, true, (27953/250000)⟩, ⟨567, true, (55479/500000)⟩, ⟨269, true, (126363/1000000)⟩, ⟨256, true, (126783/1000000)⟩, ⟨789, true, (51477/500000)⟩, ⟨379, true, (52653/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 31, 33, 40, 41, 42, 43, 44, 46, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [12, 80, 5], ⟨35, true, (225937/500000)⟩⟩, ⟨.polynomial 31, [29, 81, 4], ⟨45, true, (180979/500000)⟩⟩, ⟨.polynomial 31, [53, 82, 5], ⟨47, false, (219927/500000)⟩⟩, ⟨.polynomial 61, [83, 12, 32], ⟨56, true, (72879/200000)⟩⟩, ⟨.polynomial 32, [84, 15, 6], ⟨58, true, (399773/1000000)⟩⟩, ⟨.polynomial 33, [14, 81, 58], ⟨69, true, (346437/1000000)⟩⟩, ⟨.polynomial 35, [81, 78, 27], ⟨234, true, (155529/500000)⟩⟩, ⟨.polynomial 37, [14, 40, 22], ⟨139, true, (77791/200000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (77791/200000)⟩, ⟨234, true, (155529/500000)⟩, ⟨69, true, (346437/1000000)⟩, ⟨58, true, (399773/1000000)⟩, ⟨56, true, (72879/200000)⟩, ⟨47, false, (219927/500000)⟩, ⟨45, true, (180979/500000)⟩, ⟨35, true, (225937/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [11, 68, 67], ⟨145, true, (171573/500000)⟩⟩, ⟨.polynomial 39, [69, 36, 24], ⟨149, true, (327733/1000000)⟩⟩, ⟨.polynomial 40, [69, 12, 64], ⟨158, true, (172061/500000)⟩⟩, ⟨.polynomial 41, [28, 26, 64], ⟨169, true, (333527/1000000)⟩⟩, ⟨.polynomial 69, [66, 27, 44], ⟨189, true, (323217/1000000)⟩⟩, ⟨.polynomial 62, [97, 86, 96, 6, 62], ⟨24, true, (223247/1000000)⟩⟩, ⟨.polynomial 63, [98, 39, 97, 40, 63], ⟨29, true, (28161/200000)⟩⟩, ⟨.polynomial 2, [16, 90, 96, 8, 67], ⟨346, true, (62759/500000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (62759/500000)⟩, ⟨29, true, (28161/200000)⟩, ⟨24, true, (223247/1000000)⟩, ⟨189, true, (323217/1000000)⟩, ⟨169, true, (333527/1000000)⟩, ⟨158, true, (172061/500000)⟩, ⟨149, true, (327733/1000000)⟩, ⟨145, true, (171573/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [40, 85, 90, 86, 66], ⟨138, true, (10359/100000)⟩⟩, ⟨.polynomial 64, [3, 79, 15, 52, 64], ⟨48, true, (27001/200000)⟩⟩, ⟨.polynomial 44, [11, 9, 91, 89, 41], ⟨245, true, (241741/1000000)⟩⟩, ⟨.polynomial 45, [12, 9, 92, 87, 42], ⟨249, true, (133139/500000)⟩⟩, ⟨.polynomial 46, [103, 12, 97, 44, 66], ⟨13, true, (28263/250000)⟩⟩, ⟨.polynomial 70, [104, 8, 98, 21, 67], ⟨18, true, (94543/1000000)⟩⟩, ⟨.polynomial 47, [1, 82, 100, 92, 26], ⟨14, true, (62013/500000)⟩⟩, ⟨.polynomial 48, [93, 38, 15, 83, 66], ⟨137, true, (31337/200000)⟩⟩]
def state37 : List Endpoint := [⟨137, true, (31337/200000)⟩, ⟨14, true, (62013/500000)⟩, ⟨18, true, (94543/1000000)⟩, ⟨13, true, (28263/250000)⟩, ⟨249, true, (133139/500000)⟩, ⟨245, true, (241741/1000000)⟩, ⟨48, true, (27001/200000)⟩, ⟨138, true, (10359/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [105, 55, 20, 99, 66], ⟨356, true, (184633/1000000)⟩⟩, ⟨.polynomial 8, [106, 55, 19, 100, 67], ⟨369, true, (44431/250000)⟩⟩, ⟨.polynomial 49, [32, 105, 79, 25, 0, 106, 65], ⟨379, true, (53281/500000)⟩⟩, ⟨.polynomial 66, [37, 106, 43, 107, 80, 22, 66], ⟨789, true, (3269/31250)⟩⟩, ⟨.polynomial 50, [21, 22, 96, 110, 8, 109, 76], ⟨46, true, (3947/20000)⟩⟩, ⟨.polynomial 51, [100, 42, 20, 104, 96, 101, 52], ⟨256, true, (7991/62500)⟩⟩, ⟨.polynomial 52, [20, 105, 22, 102, 98, 43, 53], ⟨269, true, (32109/250000)⟩⟩, ⟨.polynomial 11, [84, 22, 87, 50, 88, 91, 74], ⟨567, true, (22257/200000)⟩⟩]
def state38 : List Endpoint := [⟨567, true, (22257/200000)⟩, ⟨269, true, (32109/250000)⟩, ⟨256, true, (7991/62500)⟩, ⟨46, true, (3947/20000)⟩, ⟨789, true, (3269/31250)⟩, ⟨379, true, (53281/500000)⟩, ⟨369, true, (44431/250000)⟩, ⟨356, true, (184633/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [9, 85, 92, 26, 110, 50, 69], ⟨47, true, (112801/1000000)⟩⟩, ⟨.polynomial 71, [31, 86, 53, 109, 4, 89, 72], ⟨479, true, (108769/1000000)⟩⟩, ⟨.polynomial 56, [1, 114, 37], ⟨45, true, (362947/1000000)⟩⟩, ⟨.polynomial 57, [32, 49, 95], ⟨14, false, (326553/500000)⟩⟩, ⟨.polynomial 58, [3, 112, 2], ⟨49, true, (31457/100000)⟩⟩, ⟨.polynomial 68, [48, 113, 9], ⟨89, true, (346259/1000000)⟩⟩, ⟨.polynomial 13, [113, 110, 22], ⟨234, true, (155759/500000)⟩⟩, ⟨.polynomial 14, [114, 9, 14], ⟨235, true, (405489/1000000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (405489/1000000)⟩, ⟨234, true, (155759/500000)⟩, ⟨89, true, (346259/1000000)⟩, ⟨49, true, (31457/100000)⟩, ⟨14, false, (326553/500000)⟩, ⟨45, true, (362947/1000000)⟩, ⟨479, true, (108769/1000000)⟩, ⟨47, true, (112801/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨235, true, (405489/1000000)⟩, ⟨234, true, (155759/500000)⟩, ⟨89, true, (346259/1000000)⟩, ⟨49, true, (31457/100000)⟩, ⟨14, false, (326553/500000)⟩, ⟨45, true, (362947/1000000)⟩, ⟨479, true, (108769/1000000)⟩, ⟨47, true, (112801/1000000)⟩, ⟨567, true, (22257/200000)⟩, ⟨269, true, (32109/250000)⟩, ⟨256, true, (7991/62500)⟩, ⟨46, true, (3947/20000)⟩, ⟨789, true, (3269/31250)⟩, ⟨379, true, (53281/500000)⟩, ⟨369, true, (44431/250000)⟩, ⟨356, true, (184633/1000000)⟩, ⟨137, true, (31337/200000)⟩, ⟨14, true, (62013/500000)⟩, ⟨18, true, (94543/1000000)⟩, ⟨13, true, (28263/250000)⟩, ⟨249, true, (133139/500000)⟩, ⟨245, true, (241741/1000000)⟩, ⟨48, true, (27001/200000)⟩, ⟨138, true, (10359/100000)⟩, ⟨29, true, (28161/200000)⟩, ⟨169, true, (333527/1000000)⟩, ⟨158, true, (172061/500000)⟩, ⟨145, true, (171573/500000)⟩, ⟨69, true, (346437/1000000)⟩, ⟨58, true, (399773/1000000)⟩, ⟨35, true, (225937/500000)⟩, ⟨128, true, (261917/1000000)⟩, ⟨34, true, (68473/250000)⟩, ⟨457, true, (78573/500000)⟩, ⟨127, true, (126411/1000000)⟩, ⟨67, true, (160437/1000000)⟩, ⟨179, true, (127263/1000000)⟩, ⟨269, false, (400361/1000000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 34, 35, 39, 40, 41, 43, 48, 49, 55, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [79, 9, 14], ⟨239, true, (9979/25000)⟩⟩, ⟨.polynomial 16, [17, 14, 37], ⟨139, true, (39051/100000)⟩⟩, ⟨.polynomial 17, [27, 39], ⟨129, true, (202997/1000000)⟩⟩, ⟨.polynomial 18, [3, 48], ⟨258, true, (38349/125000)⟩⟩, ⟨.polynomial 60, [3, 49], ⟨289, true, (302003/1000000)⟩⟩, ⟨.polynomial 20, [6], ⟨123, true, (155759/500000)⟩⟩, ⟨.polynomial 21, [33], ⟨134, false, (328427/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [63, 86, 92, 93, 31, 59], ⟨269, false, (399623/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, false, (399623/1000000)⟩, ⟨134, false, (328427/500000)⟩, ⟨123, true, (155759/500000)⟩, ⟨289, true, (302003/1000000)⟩, ⟨258, true, (38349/125000)⟩, ⟨129, true, (202997/1000000)⟩, ⟨139, true, (39051/100000)⟩, ⟨239, true, (9979/25000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [64, 87, 93, 94, 40, 9], ⟨346, true, (7851/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [65, 88, 94, 95, 14, 30, 84], ⟨456, true, (40051/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [66, 89, 95, 96, 27, 87, 84], ⟨146, true, (252941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [67, 90, 96, 97, 33, 50, 84], ⟨468, true, (124973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [68, 91, 97, 98, 15, 32, 84], ⟨469, true, (55829/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [69, 92, 98, 99, 42, 9, 83], ⟨568, true, (102351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [70, 93, 99, 100, 96, 48, 30], ⟨167, true, (56917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [71, 94, 100, 101, 33, 46, 38], ⟨168, true, (132399/1000000)⟩⟩]
def state41 : List Endpoint := [⟨168, true, (132399/1000000)⟩, ⟨167, true, (56917/500000)⟩, ⟨568, true, (102351/500000)⟩, ⟨469, true, (55829/250000)⟩, ⟨468, true, (124973/1000000)⟩, ⟨146, true, (252941/1000000)⟩, ⟨456, true, (40051/200000)⟩, ⟨346, true, (7851/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [72, 95, 101, 102, 18, 11, 83], ⟨689, true, (192191/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [60, 25, 52, 101, 98, 79, 42], ⟨179, true, (63749/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [60, 75, 98, 53, 56, 62], ⟨17, false, (76409/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [73, 10, 95, 98, 106, 38, 36], ⟨16, true, (100197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [74, 11, 96, 99, 14, 97], ⟨126, true, (103701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 84, 85, 54, 53, 51, 40], ⟨37, true, (38757/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [70, 85, 86, 55, 44, 51, 40], ⟨78, true, (75199/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [71, 86, 87, 56, 11, 9, 7], ⟨678, true, (69941/500000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (69941/500000)⟩, ⟨78, true, (75199/500000)⟩, ⟨37, true, (38757/200000)⟩, ⟨126, true, (103701/1000000)⟩, ⟨16, true, (100197/1000000)⟩, ⟨17, false, (76409/250000)⟩, ⟨179, true, (63749/500000)⟩, ⟨689, true, (192191/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 6, 30, 88, 35, 4, 52], ⟨67, true, (161503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [72, 7, 31, 89, 102, 22], ⟨127, true, (31703/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [73, 8, 32, 90, 100, 24], ⟨137, true, (15711/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [74, 9, 33, 91, 18, 95, 41], ⟨367, true, (56957/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [69, 85, 10, 13, 99, 43, 97], ⟨357, true, (167463/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [70, 86, 11, 14, 97, 78], ⟨137, false, (100673/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [71, 87, 12, 15, 57, 20, 95], ⟨457, true, (157711/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [72, 88, 13, 16, 57, 17, 90], ⟨578, true, (158863/1000000)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (158863/1000000)⟩, ⟨457, true, (157711/1000000)⟩, ⟨137, false, (100673/250000)⟩, ⟨357, true, (167463/1000000)⟩, ⟨367, true, (56957/500000)⟩, ⟨137, true, (15711/100000)⟩, ⟨127, true, (31703/250000)⟩, ⟨67, true, (161503/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨578, true, (158863/1000000)⟩, ⟨457, true, (157711/1000000)⟩, ⟨137, false, (100673/250000)⟩, ⟨357, true, (167463/1000000)⟩, ⟨367, true, (56957/500000)⟩, ⟨137, true, (15711/100000)⟩, ⟨127, true, (31703/250000)⟩, ⟨67, true, (161503/1000000)⟩, ⟨678, true, (69941/500000)⟩, ⟨78, true, (75199/500000)⟩, ⟨37, true, (38757/200000)⟩, ⟨126, true, (103701/1000000)⟩, ⟨17, false, (76409/250000)⟩, ⟨179, true, (63749/500000)⟩, ⟨689, true, (192191/1000000)⟩, ⟨167, true, (56917/500000)⟩, ⟨469, true, (55829/250000)⟩, ⟨146, true, (252941/1000000)⟩, ⟨456, true, (40051/200000)⟩, ⟨346, true, (7851/62500)⟩, ⟨269, false, (399623/1000000)⟩, ⟨134, false, (328427/500000)⟩, ⟨123, true, (155759/500000)⟩, ⟨129, true, (202997/1000000)⟩, ⟨239, true, (9979/25000)⟩, ⟨14, false, (326553/500000)⟩, ⟨479, true, (108769/1000000)⟩, ⟨47, true, (112801/1000000)⟩, ⟨567, true, (22257/200000)⟩, ⟨269, true, (32109/250000)⟩, ⟨256, true, (7991/62500)⟩, ⟨789, true, (3269/31250)⟩, ⟨379, true, (53281/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 29, 31, 36, 38, 39, 40, 41, 42, 44, 45, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [69, 25], ⟨34, true, (274553/1000000)⟩⟩, ⟨.polynomial 29, [23, 41], ⟨128, true, (262581/1000000)⟩⟩, ⟨.polynomial 30, [12, 81, 5], ⟨35, true, (56781/125000)⟩⟩, ⟨.polynomial 31, [30, 82, 4], ⟨45, true, (45439/125000)⟩⟩, ⟨.polynomial 31, [54, 83, 5], ⟨47, false, (439289/1000000)⟩⟩, ⟨.polynomial 61, [84, 12, 33], ⟨56, true, (91447/250000)⟩⟩, ⟨.polynomial 32, [85, 15, 6], ⟨58, true, (402261/1000000)⟩⟩, ⟨.polynomial 33, [14, 82, 59], ⟨69, true, (347503/1000000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (347503/1000000)⟩, ⟨58, true, (402261/1000000)⟩, ⟨56, true, (91447/250000)⟩, ⟨47, false, (439289/1000000)⟩, ⟨45, true, (45439/125000)⟩, ⟨35, true, (56781/125000)⟩, ⟨128, true, (262581/1000000)⟩, ⟨34, true, (274553/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [82, 79, 27], ⟨234, true, (4869/15625)⟩⟩, ⟨.polynomial 37, [14, 41, 22], ⟨139, true, (39117/100000)⟩⟩, ⟨.polynomial 38, [11, 69, 68], ⟨145, true, (343711/1000000)⟩⟩, ⟨.polynomial 39, [70, 37, 24], ⟨149, true, (329267/1000000)⟩⟩, ⟨.polynomial 40, [70, 12, 65], ⟨158, true, (344863/1000000)⟩⟩, ⟨.polynomial 41, [28, 26, 65], ⟨169, true, (83583/250000)⟩⟩, ⟨.polynomial 69, [67, 27, 45], ⟨189, true, (162553/500000)⟩⟩, ⟨.polynomial 62, [98, 87, 97, 6, 63], ⟨24, true, (111663/500000)⟩⟩]
def state45 : List Endpoint := [⟨24, true, (111663/500000)⟩, ⟨189, true, (162553/500000)⟩, ⟨169, true, (83583/250000)⟩, ⟨158, true, (344863/1000000)⟩, ⟨149, true, (329267/1000000)⟩, ⟨145, true, (343711/1000000)⟩, ⟨139, true, (39117/100000)⟩, ⟨234, true, (4869/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [99, 39, 98, 40, 64], ⟨29, true, (142059/1000000)⟩⟩, ⟨.polynomial 2, [16, 91, 97, 8, 68], ⟨346, true, (125779/1000000)⟩⟩, ⟨.polynomial 42, [40, 86, 91, 87, 67], ⟨138, true, (103701/1000000)⟩⟩, ⟨.polynomial 64, [3, 80, 15, 53, 65], ⟨48, true, (67733/500000)⟩⟩, ⟨.polynomial 44, [11, 9, 92, 90, 41], ⟨245, true, (12143/50000)⟩⟩, ⟨.polynomial 45, [12, 9, 93, 88, 42], ⟨249, true, (267901/1000000)⟩⟩, ⟨.polynomial 46, [104, 12, 98, 44, 67], ⟨13, true, (113537/1000000)⟩⟩, ⟨.polynomial 70, [105, 8, 99, 21, 68], ⟨18, true, (18991/200000)⟩⟩]
def state46 : List Endpoint := [⟨18, true, (18991/200000)⟩, ⟨13, true, (113537/1000000)⟩, ⟨249, true, (267901/1000000)⟩, ⟨245, true, (12143/50000)⟩, ⟨48, true, (67733/500000)⟩, ⟨138, true, (103701/1000000)⟩, ⟨346, true, (125779/1000000)⟩, ⟨29, true, (142059/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 47, [1, 83, 101, 93, 26], ⟨14, true, (62119/500000)⟩⟩, ⟨.polynomial 48, [94, 38, 15, 84, 67], ⟨137, true, (157217/1000000)⟩⟩, ⟨.polynomial 65, [106, 56, 20, 100, 67], ⟨356, true, (4639/25000)⟩⟩, ⟨.polynomial 8, [107, 56, 19, 101, 68], ⟨369, true, (22363/125000)⟩⟩, ⟨.polynomial 49, [32, 106, 80, 25, 0, 107, 66], ⟨379, true, (107151/1000000)⟩⟩, ⟨.polynomial 66, [37, 107, 43, 108, 81, 22, 67], ⟨789, true, (4213/40000)⟩⟩, ⟨.polynomial 50, [21, 22, 97, 111, 8, 110, 77], ⟨46, true, (24781/125000)⟩⟩, ⟨.polynomial 51, [101, 42, 20, 105, 97, 102, 52], ⟨256, true, (128253/1000000)⟩⟩]
def state47 : List Endpoint := [⟨256, true, (128253/1000000)⟩, ⟨46, true, (24781/125000)⟩, ⟨789, true, (4213/40000)⟩, ⟨379, true, (107151/1000000)⟩, ⟨369, true, (22363/125000)⟩, ⟨356, true, (4639/25000)⟩, ⟨137, true, (157217/1000000)⟩, ⟨14, true, (62119/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [20, 106, 22, 103, 99, 43, 53], ⟨269, true, (129293/1000000)⟩⟩, ⟨.polynomial 11, [85, 22, 88, 50, 89, 92, 75], ⟨567, true, (11143/100000)⟩⟩, ⟨.polynomial 53, [9, 86, 93, 26, 111, 50, 70], ⟨47, true, (113241/1000000)⟩⟩, ⟨.polynomial 71, [31, 87, 53, 110, 4, 90, 73], ⟨479, true, (21859/200000)⟩⟩, ⟨.polynomial 56, [1, 115, 37], ⟨45, true, (22747/62500)⟩⟩, ⟨.polynomial 57, [32, 49, 96], ⟨14, false, (26077/40000)⟩⟩, ⟨.polynomial 58, [3, 113, 2], ⟨49, true, (19721/62500)⟩⟩, ⟨.polynomial 68, [48, 114, 9], ⟨89, true, (348723/1000000)⟩⟩]
def state48 : List Endpoint := [⟨89, true, (348723/1000000)⟩, ⟨49, true, (19721/62500)⟩, ⟨14, false, (26077/40000)⟩, ⟨45, true, (22747/62500)⟩, ⟨479, true, (21859/200000)⟩, ⟨47, true, (113241/1000000)⟩, ⟨567, true, (11143/100000)⟩, ⟨269, true, (129293/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨89, true, (348723/1000000)⟩, ⟨49, true, (19721/62500)⟩, ⟨14, false, (26077/40000)⟩, ⟨45, true, (22747/62500)⟩, ⟨479, true, (21859/200000)⟩, ⟨47, true, (113241/1000000)⟩, ⟨567, true, (11143/100000)⟩, ⟨269, true, (129293/1000000)⟩, ⟨256, true, (128253/1000000)⟩, ⟨46, true, (24781/125000)⟩, ⟨789, true, (4213/40000)⟩, ⟨379, true, (107151/1000000)⟩, ⟨369, true, (22363/125000)⟩, ⟨356, true, (4639/25000)⟩, ⟨137, true, (157217/1000000)⟩, ⟨14, true, (62119/500000)⟩, ⟨18, true, (18991/200000)⟩, ⟨13, true, (113537/1000000)⟩, ⟨249, true, (267901/1000000)⟩, ⟨245, true, (12143/50000)⟩, ⟨48, true, (67733/500000)⟩, ⟨138, true, (103701/1000000)⟩, ⟨346, true, (125779/1000000)⟩, ⟨29, true, (142059/1000000)⟩, ⟨169, true, (83583/250000)⟩, ⟨158, true, (344863/1000000)⟩, ⟨145, true, (343711/1000000)⟩, ⟨69, true, (347503/1000000)⟩, ⟨58, true, (402261/1000000)⟩, ⟨35, true, (56781/125000)⟩, ⟨128, true, (262581/1000000)⟩, ⟨34, true, (274553/1000000)⟩, ⟨457, true, (157711/1000000)⟩, ⟨127, true, (31703/250000)⟩, ⟨67, true, (161503/1000000)⟩, ⟨179, true, (63749/500000)⟩, ⟨269, false, (399623/1000000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 32, 33, 37, 38, 39, 41, 46, 47, 53, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [78, 75, 22], ⟨234, true, (311779/1000000)⟩⟩, ⟨.polynomial 14, [79, 9, 14], ⟨235, true, (406813/1000000)⟩⟩, ⟨.polynomial 15, [80, 9, 14], ⟨239, true, (401197/1000000)⟩⟩, ⟨.polynomial 16, [17, 14, 38], ⟨139, true, (195933/500000)⟩⟩, ⟨.polynomial 17, [28, 40], ⟨129, true, (203729/1000000)⟩⟩, ⟨.polynomial 18, [3, 49], ⟨258, true, (153897/500000)⟩⟩, ⟨.polynomial 60, [3, 50], ⟨289, true, (37943/125000)⟩⟩, ⟨.polynomial 20, [6], ⟨123, true, (311779/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (311779/1000000)⟩, ⟨289, true, (37943/125000)⟩, ⟨258, true, (153897/500000)⟩, ⟨129, true, (203729/1000000)⟩, ⟨139, true, (195933/500000)⟩, ⟨239, true, (401197/1000000)⟩, ⟨235, true, (406813/1000000)⟩, ⟨234, true, (311779/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 21, [34], ⟨134, false, (656289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [64, 87, 93, 94, 32, 60], ⟨269, false, (199677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [65, 88, 94, 95, 41, 9], ⟨346, true, (62907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [66, 89, 95, 96, 14, 30, 85], ⟨456, true, (200711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [67, 90, 96, 97, 27, 88, 85], ⟨146, true, (126531/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [68, 91, 97, 98, 33, 51, 85], ⟨468, true, (7817/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [69, 92, 98, 99, 15, 32, 85], ⟨469, true, (3498/15625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [70, 93, 99, 100, 43, 9, 84], ⟨568, true, (205451/1000000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (205451/1000000)⟩, ⟨469, true, (3498/15625)⟩, ⟨468, true, (7817/62500)⟩, ⟨146, true, (126531/500000)⟩, ⟨456, true, (200711/1000000)⟩, ⟨346, true, (62907/500000)⟩, ⟨269, false, (199677/500000)⟩, ⟨134, false, (656289/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [71, 94, 100, 101, 97, 49, 30], ⟨167, true, (57017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [72, 95, 101, 102, 33, 47, 38], ⟨168, true, (83/625)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [73, 96, 102, 103, 18, 11, 84], ⟨689, true, (193051/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [61, 25, 53, 102, 99, 80, 43], ⟨179, true, (63807/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [61, 76, 99, 54, 57, 63], ⟨17, false, (152673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [74, 10, 96, 99, 107, 38, 36], ⟨16, true, (20059/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [75, 11, 97, 100, 14, 98], ⟨126, true, (51869/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 85, 86, 55, 54, 52, 40], ⟨37, true, (194603/1000000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (194603/1000000)⟩, ⟨126, true, (51869/500000)⟩, ⟨16, true, (20059/200000)⟩, ⟨17, false, (152673/500000)⟩, ⟨179, true, (63807/500000)⟩, ⟨689, true, (193051/1000000)⟩, ⟨168, true, (83/625)⟩, ⟨167, true, (57017/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [71, 86, 87, 56, 44, 52, 40], ⟨78, true, (151153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [72, 87, 88, 57, 24, 23, 17], ⟨237, true, (163567/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [73, 88, 89, 58, 98, 95, 47], ⟨378, true, (23983/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [74, 89, 90, 59, 13, 11, 9], ⟨678, true, (8761/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [74, 8, 32, 91, 37, 6, 55], ⟨67, true, (32391/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [75, 9, 33, 92, 105, 24], ⟨127, true, (15877/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [76, 10, 34, 93, 103, 26], ⟨137, true, (31483/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [77, 11, 35, 94, 20, 98, 43], ⟨367, true, (22831/200000)⟩⟩]
def state52 : List Endpoint := [⟨367, true, (22831/200000)⟩, ⟨137, true, (31483/200000)⟩, ⟨127, true, (15877/125000)⟩, ⟨67, true, (32391/200000)⟩, ⟨678, true, (8761/62500)⟩, ⟨378, true, (23983/250000)⟩, ⟨237, true, (163567/500000)⟩, ⟨78, true, (151153/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨367, true, (22831/200000)⟩, ⟨137, true, (31483/200000)⟩, ⟨127, true, (15877/125000)⟩, ⟨67, true, (32391/200000)⟩, ⟨678, true, (8761/62500)⟩, ⟨378, true, (23983/250000)⟩, ⟨237, true, (163567/500000)⟩, ⟨78, true, (151153/1000000)⟩, ⟨37, true, (194603/1000000)⟩, ⟨126, true, (51869/500000)⟩, ⟨17, false, (152673/500000)⟩, ⟨179, true, (63807/500000)⟩, ⟨689, true, (193051/1000000)⟩, ⟨167, true, (57017/500000)⟩, ⟨568, true, (205451/1000000)⟩, ⟨469, true, (3498/15625)⟩, ⟨146, true, (126531/500000)⟩, ⟨456, true, (200711/1000000)⟩, ⟨346, true, (62907/500000)⟩, ⟨269, false, (199677/500000)⟩, ⟨134, false, (656289/1000000)⟩, ⟨123, true, (311779/1000000)⟩, ⟨129, true, (203729/1000000)⟩, ⟨239, true, (401197/1000000)⟩, ⟨14, false, (26077/40000)⟩, ⟨479, true, (21859/200000)⟩, ⟨47, true, (113241/1000000)⟩, ⟨567, true, (11143/100000)⟩, ⟨269, true, (129293/1000000)⟩, ⟨256, true, (128253/1000000)⟩, ⟨789, true, (4213/40000)⟩, ⟨379, true, (107151/1000000)⟩, ⟨356, true, (4639/25000)⟩, ⟨158, true, (344863/1000000)⟩, ⟨145, true, (343711/1000000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 29, 34, 36, 37, 38, 39, 40, 42, 43, 45, 57, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [38, 54, 11, 13, 68, 32, 66], ⟨357, true, (20961/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [39, 55, 12, 14, 66, 47], ⟨137, false, (402533/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [40, 56, 13, 15, 36, 19, 64], ⟨457, true, (78963/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [41, 57, 14, 16, 36, 17, 59], ⟨578, true, (79587/500000)⟩⟩, ⟨.polynomial 27, [75, 28], ⟨34, true, (34353/125000)⟩⟩, ⟨.polynomial 29, [26, 47], ⟨128, true, (262801/1000000)⟩⟩, ⟨.polynomial 30, [14, 87, 5], ⟨35, true, (455291/1000000)⟩⟩, ⟨.polynomial 31, [33, 88, 4], ⟨45, true, (364167/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (364167/1000000)⟩, ⟨35, true, (455291/1000000)⟩, ⟨128, true, (262801/1000000)⟩, ⟨34, true, (34353/125000)⟩, ⟨578, true, (79587/500000)⟩, ⟨457, true, (78963/500000)⟩, ⟨137, false, (402533/1000000)⟩, ⟨357, true, (20961/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [60, 89, 5], ⟨47, false, (219537/500000)⟩⟩, ⟨.polynomial 61, [90, 12, 36], ⟨56, true, (73277/200000)⟩⟩, ⟨.polynomial 32, [91, 17, 6], ⟨58, true, (403327/1000000)⟩⟩, ⟨.polynomial 33, [14, 88, 65], ⟨69, true, (69591/200000)⟩⟩, ⟨.polynomial 35, [88, 85, 30], ⟨234, true, (155907/500000)⟩⟩, ⟨.polynomial 37, [14, 44, 24], ⟨139, true, (19609/50000)⟩⟩, ⟨.polynomial 38, [11, 75, 74], ⟨145, true, (171963/500000)⟩⟩, ⟨.polynomial 39, [76, 40, 26], ⟨149, true, (329909/1000000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (329909/1000000)⟩, ⟨145, true, (171963/500000)⟩, ⟨139, true, (19609/50000)⟩, ⟨234, true, (155907/500000)⟩, ⟨69, true, (69591/200000)⟩, ⟨58, true, (403327/1000000)⟩, ⟨56, true, (73277/200000)⟩, ⟨47, false, (219537/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [76, 12, 71], ⟨158, true, (172587/500000)⟩⟩, ⟨.polynomial 41, [30, 28, 71], ⟨169, true, (41831/125000)⟩⟩, ⟨.polynomial 69, [73, 29, 48], ⟨189, true, (325939/1000000)⟩⟩, ⟨.polynomial 62, [104, 93, 103, 6, 69], ⟨24, true, (111677/500000)⟩⟩, ⟨.polynomial 63, [105, 42, 104, 43, 70], ⟨29, true, (2229/15625)⟩⟩, ⟨.polynomial 2, [16, 97, 103, 8, 74], ⟨346, true, (3147/25000)⟩⟩, ⟨.polynomial 42, [43, 92, 97, 93, 73], ⟨138, true, (51869/500000)⟩⟩, ⟨.polynomial 64, [3, 86, 15, 59, 71], ⟨48, true, (135659/1000000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (135659/1000000)⟩, ⟨138, true, (51869/500000)⟩, ⟨346, true, (3147/25000)⟩, ⟨29, true, (2229/15625)⟩, ⟨24, true, (111677/500000)⟩, ⟨189, true, (325939/1000000)⟩, ⟨169, true, (41831/125000)⟩, ⟨158, true, (172587/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 44, [11, 9, 98, 96, 44], ⟨245, true, (9731/40000)⟩⟩, ⟨.polynomial 45, [12, 9, 99, 94, 45], ⟨249, true, (33567/125000)⟩⟩, ⟨.polynomial 46, [110, 12, 104, 47, 73], ⟨13, true, (56871/500000)⟩⟩, ⟨.polynomial 70, [111, 8, 105, 21, 74], ⟨18, true, (47563/500000)⟩⟩, ⟨.polynomial 47, [1, 89, 107, 99, 26], ⟨14, true, (62167/500000)⟩⟩, ⟨.polynomial 48, [100, 40, 15, 90, 73], ⟨137, true, (31493/200000)⟩⟩, ⟨.polynomial 65, [112, 59, 20, 106, 73], ⟨356, true, (185933/1000000)⟩⟩, ⟨.polynomial 8, [113, 59, 19, 107, 74], ⟨369, true, (44849/250000)⟩⟩]
def state56 : List Endpoint := [⟨369, true, (44849/250000)⟩, ⟨356, true, (185933/1000000)⟩, ⟨137, true, (31493/200000)⟩, ⟨14, true, (62167/500000)⟩, ⟨18, true, (47563/500000)⟩, ⟨13, true, (56871/500000)⟩, ⟨249, true, (33567/125000)⟩, ⟨245, true, (9731/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [32, 112, 86, 25, 0, 113, 72], ⟨379, true, (53703/500000)⟩⟩, ⟨.polynomial 66, [37, 113, 45, 114, 87, 22, 73], ⟨789, true, (26411/250000)⟩⟩, ⟨.polynomial 50, [21, 22, 103, 117, 8, 116, 83], ⟨46, true, (39721/200000)⟩⟩, ⟨.polynomial 51, [107, 44, 20, 111, 103, 108, 55], ⟨256, true, (128401/1000000)⟩⟩, ⟨.polynomial 52, [20, 112, 22, 109, 105, 45, 56], ⟨269, true, (8103/62500)⟩⟩, ⟨.polynomial 11, [91, 22, 94, 53, 95, 98, 81], ⟨567, true, (22297/200000)⟩⟩, ⟨.polynomial 53, [9, 92, 99, 26, 117, 53, 76], ⟨47, true, (113421/1000000)⟩⟩, ⟨.polynomial 71, [31, 93, 56, 116, 4, 96, 79], ⟨479, true, (54753/500000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (54753/500000)⟩, ⟨47, true, (113421/1000000)⟩, ⟨567, true, (22297/200000)⟩, ⟨269, true, (8103/62500)⟩, ⟨256, true, (128401/1000000)⟩, ⟨46, true, (39721/200000)⟩, ⟨789, true, (26411/250000)⟩, ⟨379, true, (53703/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨479, true, (54753/500000)⟩, ⟨47, true, (113421/1000000)⟩, ⟨567, true, (22297/200000)⟩, ⟨269, true, (8103/62500)⟩, ⟨256, true, (128401/1000000)⟩, ⟨46, true, (39721/200000)⟩, ⟨789, true, (26411/250000)⟩, ⟨379, true, (53703/500000)⟩, ⟨369, true, (44849/250000)⟩, ⟨356, true, (185933/1000000)⟩, ⟨137, true, (31493/200000)⟩, ⟨14, true, (62167/500000)⟩, ⟨18, true, (47563/500000)⟩, ⟨13, true, (56871/500000)⟩, ⟨249, true, (33567/125000)⟩, ⟨245, true, (9731/40000)⟩, ⟨48, true, (135659/1000000)⟩, ⟨138, true, (51869/500000)⟩, ⟨346, true, (3147/25000)⟩, ⟨29, true, (2229/15625)⟩, ⟨169, true, (41831/125000)⟩, ⟨158, true, (172587/500000)⟩, ⟨145, true, (171963/500000)⟩, ⟨69, true, (69591/200000)⟩, ⟨58, true, (403327/1000000)⟩, ⟨47, false, (219537/500000)⟩, ⟨35, true, (455291/1000000)⟩, ⟨34, true, (34353/125000)⟩, ⟨457, true, (78963/500000)⟩, ⟨127, true, (15877/125000)⟩, ⟨67, true, (32391/200000)⟩, ⟨378, true, (23983/250000)⟩, ⟨237, true, (163567/500000)⟩, ⟨78, true, (151153/1000000)⟩, ⟨17, false, (152673/500000)⟩, ⟨179, true, (63807/500000)⟩, ⟨269, false, (199677/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 28, 29, 31, 33, 35, 37, 42, 43, 45, 46, 47, 50, 51, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 56, [1, 83, 28], ⟨45, true, (364347/1000000)⟩⟩, ⟨.polynomial 57, [26, 35, 64], ⟨14, false, (32571/50000)⟩⟩, ⟨.polynomial 58, [3, 81, 2], ⟨49, true, (315927/1000000)⟩⟩, ⟨.polynomial 68, [36, 82, 9], ⟨89, true, (349797/1000000)⟩⟩, ⟨.polynomial 13, [82, 79, 22], ⟨234, true, (7797/25000)⟩⟩, ⟨.polynomial 14, [83, 9, 14], ⟨235, true, (203667/500000)⟩⟩, ⟨.polynomial 15, [84, 9, 14], ⟨239, true, (100511/250000)⟩⟩, ⟨.polynomial 16, [17, 14, 42], ⟨139, true, (78497/200000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (78497/200000)⟩, ⟨239, true, (100511/250000)⟩, ⟨235, true, (203667/500000)⟩, ⟨234, true, (7797/25000)⟩, ⟨89, true, (349797/1000000)⟩, ⟨49, true, (315927/1000000)⟩, ⟨14, false, (32571/50000)⟩, ⟨45, true, (364347/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [28, 44], ⟨129, true, (204009/1000000)⟩⟩, ⟨.polynomial 18, [3, 53], ⟨258, true, (77047/250000)⟩⟩, ⟨.polynomial 72, [42, 54], ⟨278, true, (247509/1000000)⟩⟩, ⟨.polynomial 60, [4, 55], ⟨289, true, (60837/200000)⟩⟩, ⟨.polynomial 20, [7], ⟨123, true, (7797/25000)⟩⟩, ⟨.polynomial 21, [35], ⟨134, false, (328037/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [69, 92, 98, 99, 33, 65], ⟨269, false, (199613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [70, 93, 99, 100, 42, 10], ⟨346, true, (62947/500000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (62947/500000)⟩, ⟨269, false, (199613/500000)⟩, ⟨134, false, (328037/500000)⟩, ⟨123, true, (7797/25000)⟩, ⟨289, true, (60837/200000)⟩, ⟨278, true, (247509/1000000)⟩, ⟨258, true, (77047/250000)⟩, ⟨129, true, (204009/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [71, 94, 100, 101, 15, 31, 90], ⟨456, true, (40177/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [72, 95, 101, 102, 28, 93, 90], ⟨146, true, (253117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [73, 96, 102, 103, 15, 32, 89], ⟨469, true, (56023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [74, 97, 103, 104, 43, 9, 88], ⟨568, true, (51441/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [75, 98, 104, 105, 101, 49, 30], ⟨167, true, (114131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [76, 99, 105, 106, 54, 10, 52], ⟨678, true, (70153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [77, 100, 106, 107, 18, 10, 88], ⟨689, true, (193419/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [65, 25, 53, 106, 103, 84, 43], ⟨179, true, (127659/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (127659/1000000)⟩, ⟨689, true, (193419/1000000)⟩, ⟨678, true, (70153/500000)⟩, ⟨167, true, (114131/1000000)⟩, ⟨568, true, (51441/250000)⟩, ⟨469, true, (56023/250000)⟩, ⟨146, true, (253117/1000000)⟩, ⟨456, true, (40177/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [65, 80, 103, 54, 61, 67], ⟨17, false, (305223/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [78, 9, 100, 103, 111, 38, 36], ⟨16, true, (50169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [79, 10, 101, 104, 13, 102], ⟨126, true, (12969/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [74, 89, 90, 55, 54, 53, 40], ⟨37, true, (97477/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 90, 91, 56, 44, 52, 40], ⟨78, true, (9467/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [76, 91, 92, 57, 24, 23, 16], ⟨237, true, (327303/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [77, 92, 93, 58, 102, 99, 47], ⟨378, true, (47973/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [77, 7, 31, 94, 36, 5, 54], ⟨67, true, (162141/1000000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (162141/1000000)⟩, ⟨378, true, (47973/500000)⟩, ⟨237, true, (327303/1000000)⟩, ⟨78, true, (9467/62500)⟩, ⟨37, true, (97477/500000)⟩, ⟨126, true, (12969/125000)⟩, ⟨16, true, (50169/500000)⟩, ⟨17, false, (305223/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨67, true, (162141/1000000)⟩, ⟨378, true, (47973/500000)⟩, ⟨237, true, (327303/1000000)⟩, ⟨78, true, (9467/62500)⟩, ⟨37, true, (97477/500000)⟩, ⟨126, true, (12969/125000)⟩, ⟨17, false, (305223/1000000)⟩, ⟨179, true, (127659/1000000)⟩, ⟨689, true, (193419/1000000)⟩, ⟨678, true, (70153/500000)⟩, ⟨167, true, (114131/1000000)⟩, ⟨568, true, (51441/250000)⟩, ⟨469, true, (56023/250000)⟩, ⟨146, true, (253117/1000000)⟩, ⟨456, true, (40177/200000)⟩, ⟨346, true, (62947/500000)⟩, ⟨269, false, (199613/500000)⟩, ⟨134, false, (328037/500000)⟩, ⟨123, true, (7797/25000)⟩, ⟨129, true, (204009/1000000)⟩, ⟨139, true, (78497/200000)⟩, ⟨239, true, (100511/250000)⟩, ⟨14, false, (32571/50000)⟩, ⟨479, true, (54753/500000)⟩, ⟨47, true, (113421/1000000)⟩, ⟨567, true, (22297/200000)⟩, ⟨269, true, (8103/62500)⟩, ⟨256, true, (128401/1000000)⟩, ⟨789, true, (26411/250000)⟩, ⟨379, true, (53703/500000)⟩, ⟨369, true, (44849/250000)⟩, ⟨356, true, (185933/1000000)⟩, ⟨158, true, (172587/500000)⟩, ⟨145, true, (171963/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 53, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [43, 7, 23, 60, 73, 19], ⟨127, true, (25419/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [44, 8, 24, 61, 71, 21], ⟨137, true, (39387/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [45, 9, 25, 62, 17, 66, 32], ⟨367, true, (22851/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [40, 56, 10, 13, 70, 34, 68], ⟨357, true, (167779/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [41, 57, 11, 14, 68, 49], ⟨137, false, (50309/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [42, 58, 12, 15, 38, 19, 66], ⟨457, true, (158009/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [43, 59, 13, 16, 38, 17, 61], ⟨578, true, (159303/1000000)⟩⟩, ⟨.polynomial 27, [77, 29], ⟨34, true, (13747/50000)⟩⟩]
def state62 : List Endpoint := [⟨34, true, (13747/50000)⟩, ⟨578, true, (159303/1000000)⟩, ⟨457, true, (158009/1000000)⟩, ⟨137, false, (50309/125000)⟩, ⟨357, true, (167779/1000000)⟩, ⟨367, true, (22851/200000)⟩, ⟨137, true, (39387/250000)⟩, ⟨127, true, (25419/200000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 29, [26, 49], ⟨128, true, (131443/500000)⟩⟩, ⟨.polynomial 30, [13, 89, 5], ⟨35, true, (455733/1000000)⟩⟩, ⟨.polynomial 31, [34, 90, 4], ⟨45, true, (36443/100000)⟩⟩, ⟨.polynomial 31, [62, 91, 5], ⟨47, false, (438991/1000000)⟩⟩, ⟨.polynomial 61, [92, 12, 37], ⟨56, true, (183313/500000)⟩⟩, ⟨.polynomial 32, [93, 16, 6], ⟨58, true, (16151/40000)⟩⟩, ⟨.polynomial 33, [14, 90, 67], ⟨69, true, (348141/1000000)⟩⟩, ⟨.polynomial 35, [90, 87, 30], ⟨234, true, (155947/500000)⟩⟩]
def state63 : List Endpoint := [⟨234, true, (155947/500000)⟩, ⟨69, true, (348141/1000000)⟩, ⟨58, true, (16151/40000)⟩, ⟨56, true, (183313/500000)⟩, ⟨47, false, (438991/1000000)⟩, ⟨45, true, (36443/100000)⟩, ⟨35, true, (455733/1000000)⟩, ⟨128, true, (131443/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 37, [14, 45, 23], ⟨139, true, (392613/1000000)⟩⟩, ⟨.polynomial 38, [11, 77, 76], ⟨145, true, (344009/1000000)⟩⟩, ⟨.polynomial 39, [78, 41, 25], ⟨149, true, (66033/200000)⟩⟩, ⟨.polynomial 40, [78, 12, 73], ⟨158, true, (345303/1000000)⟩⟩, ⟨.polynomial 41, [30, 27, 73], ⟨169, true, (33479/100000)⟩⟩, ⟨.polynomial 69, [75, 28, 49], ⟨189, true, (326303/1000000)⟩⟩, ⟨.polynomial 62, [106, 95, 105, 6, 71], ⟨24, true, (44673/200000)⟩⟩, ⟨.polynomial 63, [107, 42, 106, 44, 72], ⟨29, true, (71447/500000)⟩⟩]
def state64 : List Endpoint := [⟨29, true, (71447/500000)⟩, ⟨24, true, (44673/200000)⟩, ⟨189, true, (326303/1000000)⟩, ⟨169, true, (33479/100000)⟩, ⟨158, true, (345303/1000000)⟩, ⟨149, true, (66033/200000)⟩, ⟨145, true, (344009/1000000)⟩, ⟨139, true, (392613/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 2, [16, 99, 105, 8, 76], ⟨346, true, (62961/500000)⟩⟩, ⟨.polynomial 42, [43, 94, 99, 95, 75], ⟨138, true, (12969/125000)⟩⟩, ⟨.polynomial 64, [3, 88, 15, 61, 73], ⟨48, true, (135737/1000000)⟩⟩, ⟨.polynomial 44, [11, 9, 100, 98, 44], ⟨245, true, (60859/250000)⟩⟩, ⟨.polynomial 45, [12, 9, 101, 96, 45], ⟨249, true, (134393/500000)⟩⟩, ⟨.polynomial 46, [112, 12, 106, 47, 75], ⟨13, true, (28457/250000)⟩⟩, ⟨.polynomial 70, [113, 8, 107, 21, 76], ⟨18, true, (47599/500000)⟩⟩, ⟨.polynomial 47, [1, 91, 109, 101, 26], ⟨14, true, (124373/1000000)⟩⟩]
def state65 : List Endpoint := [⟨14, true, (124373/1000000)⟩, ⟨18, true, (47599/500000)⟩, ⟨13, true, (28457/250000)⟩, ⟨249, true, (134393/500000)⟩, ⟨245, true, (60859/250000)⟩, ⟨48, true, (135737/1000000)⟩, ⟨138, true, (12969/125000)⟩, ⟨346, true, (62961/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 48, [102, 39, 15, 92, 75], ⟨137, true, (2462/15625)⟩⟩, ⟨.polynomial 65, [114, 60, 20, 108, 75], ⟨356, true, (1163/6250)⟩⟩, ⟨.polynomial 8, [115, 60, 19, 109, 76], ⟨369, true, (449/2500)⟩⟩, ⟨.polynomial 49, [32, 114, 88, 25, 0, 115, 74], ⟨379, true, (107513/1000000)⟩⟩, ⟨.polynomial 66, [45, 115, 44, 116, 89, 22, 75], ⟨789, true, (105779/1000000)⟩⟩, ⟨.polynomial 50, [21, 22, 105, 119, 8, 118, 85], ⟨46, true, (159/800)⟩⟩, ⟨.polynomial 51, [109, 43, 20, 113, 105, 110, 55], ⟨256, true, (128457/1000000)⟩⟩, ⟨.polynomial 52, [20, 114, 22, 111, 107, 44, 56], ⟨269, true, (2028/15625)⟩⟩]
def state66 : List Endpoint := [⟨269, true, (2028/15625)⟩, ⟨256, true, (128457/1000000)⟩, ⟨46, true, (159/800)⟩, ⟨789, true, (105779/1000000)⟩, ⟨379, true, (107513/1000000)⟩, ⟨369, true, (449/2500)⟩, ⟨356, true, (1163/6250)⟩, ⟨137, true, (2462/15625)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨269, true, (2028/15625)⟩, ⟨256, true, (128457/1000000)⟩, ⟨46, true, (159/800)⟩, ⟨789, true, (105779/1000000)⟩, ⟨379, true, (107513/1000000)⟩, ⟨369, true, (449/2500)⟩, ⟨356, true, (1163/6250)⟩, ⟨137, true, (2462/15625)⟩, ⟨14, true, (124373/1000000)⟩, ⟨18, true, (47599/500000)⟩, ⟨13, true, (28457/250000)⟩, ⟨249, true, (134393/500000)⟩, ⟨245, true, (60859/250000)⟩, ⟨48, true, (135737/1000000)⟩, ⟨138, true, (12969/125000)⟩, ⟨346, true, (62961/500000)⟩, ⟨29, true, (71447/500000)⟩, ⟨169, true, (33479/100000)⟩, ⟨158, true, (345303/1000000)⟩, ⟨145, true, (344009/1000000)⟩, ⟨69, true, (348141/1000000)⟩, ⟨58, true, (16151/40000)⟩, ⟨47, false, (438991/1000000)⟩, ⟨45, true, (36443/100000)⟩, ⟨35, true, (455733/1000000)⟩, ⟨34, true, (13747/50000)⟩, ⟨457, true, (158009/1000000)⟩, ⟨127, true, (25419/200000)⟩, ⟨67, true, (162141/1000000)⟩, ⟨378, true, (47973/500000)⟩, ⟨237, true, (327303/1000000)⟩, ⟨78, true, (9467/62500)⟩, ⟨17, false, (305223/1000000)⟩, ⟨179, true, (127659/1000000)⟩, ⟨469, true, (56023/250000)⟩, ⟨146, true, (253117/1000000)⟩, ⟨456, true, (40177/200000)⟩, ⟨269, false, (199613/500000)⟩, ⟨16, false, (82611/200000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 25, 26, 28, 29, 30, 32, 34, 39, 40, 41, 42, 43, 46, 47, 52, 53, 54, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 11, [57, 19, 60, 35, 61, 64, 47], ⟨567, true, (111507/1000000)⟩⟩, ⟨.polynomial 53, [9, 58, 65, 21, 83, 35, 42], ⟨47, true, (113493/1000000)⟩⟩, ⟨.polynomial 71, [25, 59, 38, 82, 4, 62, 45], ⟨479, true, (109589/1000000)⟩⟩, ⟨.polynomial 56, [1, 87, 29], ⟨45, true, (182251/500000)⟩⟩, ⟨.polynomial 57, [26, 36, 68], ⟨14, false, (325607/500000)⟩⟩, ⟨.polynomial 58, [3, 85, 2], ⟨49, true, (158041/500000)⟩⟩, ⟨.polynomial 68, [37, 86, 9], ⟨89, true, (350251/1000000)⟩⟩, ⟨.polynomial 13, [86, 83, 22], ⟨234, true, (155961/500000)⟩⟩]
def state67 : List Endpoint := [⟨234, true, (155961/500000)⟩, ⟨89, true, (350251/1000000)⟩, ⟨49, true, (158041/500000)⟩, ⟨14, false, (325607/500000)⟩, ⟨45, true, (182251/500000)⟩, ⟨479, true, (109589/1000000)⟩, ⟨47, true, (113493/1000000)⟩, ⟨567, true, (111507/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 14, [87, 9, 14], ⟨235, true, (407537/1000000)⟩⟩, ⟨.polynomial 15, [88, 9, 14], ⟨239, true, (50299/125000)⟩⟩, ⟨.polynomial 16, [17, 14, 43], ⟨139, true, (19637/50000)⟩⟩, ⟨.polynomial 17, [28, 48], ⟨129, true, (102069/500000)⟩⟩, ⟨.polynomial 18, [3, 57], ⟨258, true, (308341/1000000)⟩⟩, ⟨.polynomial 72, [43, 58], ⟨278, true, (61909/250000)⟩⟩, ⟨.polynomial 60, [4, 59], ⟨289, true, (304449/1000000)⟩⟩, ⟨.polynomial 20, [7], ⟨123, true, (155961/500000)⟩⟩]
def state68 : List Endpoint := [⟨123, true, (155961/500000)⟩, ⟨289, true, (304449/1000000)⟩, ⟨278, true, (61909/250000)⟩, ⟨258, true, (308341/1000000)⟩, ⟨129, true, (102069/500000)⟩, ⟨139, true, (19637/50000)⟩, ⟨239, true, (50299/125000)⟩, ⟨235, true, (407537/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 21, [35], ⟨134, false, (655991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,9, false⟩, [73, 96, 102, 103, 33, 69], ⟨269, false, (15967/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [74, 97, 103, 104, 43, 10], ⟨346, true, (15741/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [75, 98, 104, 105, 15, 31, 94], ⟨456, true, (200953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [76, 99, 105, 106, 28, 97, 94], ⟨146, true, (253139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [77, 100, 106, 107, 15, 32, 93], ⟨469, true, (224179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [78, 101, 107, 108, 43, 9, 92], ⟨568, true, (205893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [79, 102, 108, 109, 105, 50, 30], ⟨167, true, (114171/1000000)⟩⟩]
def state69 : List Endpoint := [⟨167, true, (114171/1000000)⟩, ⟨568, true, (205893/1000000)⟩, ⟨469, true, (224179/1000000)⟩, ⟨146, true, (253139/1000000)⟩, ⟨456, true, (200953/1000000)⟩, ⟨346, true, (15741/125000)⟩, ⟨269, false, (15967/40000)⟩, ⟨134, false, (655991/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [80, 103, 109, 110, 55, 10, 53], ⟨678, true, (14041/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [81, 104, 110, 111, 18, 10, 92], ⟨689, true, (193573/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [69, 25, 54, 110, 107, 88, 43], ⟨179, true, (127679/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,1, false⟩, [69, 84, 107, 55, 65, 71], ⟨17, false, (76293/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [82, 9, 104, 107, 115, 38, 36], ⟨16, true, (20071/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [83, 10, 105, 108, 13, 106], ⟨126, true, (51879/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [78, 93, 94, 56, 55, 54, 40], ⟨37, true, (195103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [79, 94, 95, 57, 44, 52, 40], ⟨78, true, (75803/500000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (75803/500000)⟩, ⟨37, true, (195103/1000000)⟩, ⟨126, true, (51879/500000)⟩, ⟨16, true, (20071/200000)⟩, ⟨17, false, (76293/250000)⟩, ⟨179, true, (127679/1000000)⟩, ⟨689, true, (193573/1000000)⟩, ⟨678, true, (14041/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨78, true, (75803/500000)⟩, ⟨37, true, (195103/1000000)⟩, ⟨126, true, (51879/500000)⟩, ⟨16, true, (20071/200000)⟩, ⟨17, false, (76293/250000)⟩, ⟨179, true, (127679/1000000)⟩, ⟨689, true, (193573/1000000)⟩, ⟨678, true, (14041/100000)⟩, ⟨167, true, (114171/1000000)⟩, ⟨568, true, (205893/1000000)⟩, ⟨469, true, (224179/1000000)⟩, ⟨146, true, (253139/1000000)⟩, ⟨456, true, (200953/1000000)⟩, ⟨346, true, (15741/125000)⟩, ⟨269, false, (15967/40000)⟩, ⟨134, false, (655991/1000000)⟩, ⟨123, true, (155961/500000)⟩, ⟨129, true, (102069/500000)⟩, ⟨139, true, (19637/50000)⟩, ⟨235, true, (407537/1000000)⟩, ⟨234, true, (155961/500000)⟩, ⟨14, false, (325607/500000)⟩, ⟨479, true, (109589/1000000)⟩, ⟨47, true, (113493/1000000)⟩, ⟨567, true, (111507/1000000)⟩, ⟨269, true, (2028/15625)⟩, ⟨256, true, (128457/1000000)⟩, ⟨46, true, (159/800)⟩, ⟨789, true, (105779/1000000)⟩, ⟨379, true, (107513/1000000)⟩, ⟨369, true, (449/2500)⟩, ⟨356, true, (1163/6250)⟩, ⟨138, true, (12969/125000)⟩, ⟨158, true, (345303/1000000)⟩, ⟨145, true, (344009/1000000)⟩, ⟨69, true, (348141/1000000)⟩, ⟨457, true, (158009/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 24, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 46, 50, 51, 52, 58, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 59, 60, 36, 20, 19, 16], ⟨237, true, (327371/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 60, 61, 37, 70, 67, 33], ⟨378, true, (95951/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [45, 7, 24, 62, 29, 5, 37], ⟨67, true, (162217/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [46, 8, 25, 63, 76, 20], ⟨127, true, (12713/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [47, 9, 26, 64, 74, 22], ⟨137, true, (39401/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [48, 10, 27, 65, 18, 69, 35], ⟨367, true, (14287/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [45, 59, 11, 14, 73, 37, 71], ⟨357, true, (33563/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [46, 60, 12, 15, 71, 52], ⟨137, false, (100611/250000)⟩⟩]
def state71 : List Endpoint := [⟨137, false, (100611/250000)⟩, ⟨357, true, (33563/200000)⟩, ⟨367, true, (14287/125000)⟩, ⟨137, true, (39401/250000)⟩, ⟨127, true, (12713/100000)⟩, ⟨67, true, (162217/1000000)⟩, ⟨378, true, (95951/1000000)⟩, ⟨237, true, (327371/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [47, 61, 13, 16, 42, 20, 69], ⟨457, true, (158041/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [48, 62, 14, 17, 42, 18, 64], ⟨578, true, (159357/1000000)⟩⟩, ⟨.polynomial 27, [80, 31], ⟨34, true, (274987/1000000)⟩⟩, ⟨.polynomial 29, [27, 52], ⟨128, true, (131461/500000)⟩⟩, ⟨.polynomial 30, [13, 92, 5], ⟨35, true, (227959/500000)⟩⟩, ⟨.polynomial 31, [36, 93, 4], ⟨45, true, (182267/500000)⟩⟩, ⟨.polynomial 31, [65, 94, 5], ⟨47, false, (438959/1000000)⟩⟩, ⟨.polynomial 61, [95, 12, 39], ⟨56, true, (91681/250000)⟩⟩]
def state72 : List Endpoint := [⟨56, true, (91681/250000)⟩, ⟨47, false, (438959/1000000)⟩, ⟨45, true, (182267/500000)⟩, ⟨35, true, (227959/500000)⟩, ⟨128, true, (131461/500000)⟩, ⟨34, true, (274987/1000000)⟩, ⟨578, true, (159357/1000000)⟩, ⟨457, true, (158041/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 32, [96, 16, 6], ⟨58, true, (403963/1000000)⟩⟩, ⟨.polynomial 33, [14, 93, 70], ⟨69, true, (348217/1000000)⟩⟩, ⟨.polynomial 35, [93, 90, 31], ⟨234, true, (38991/125000)⟩⟩, ⟨.polynomial 37, [14, 48, 24], ⟨139, true, (98199/250000)⟩⟩, ⟨.polynomial 38, [11, 80, 79], ⟨145, true, (344041/1000000)⟩⟩, ⟨.polynomial 39, [81, 43, 26], ⟨149, true, (82567/250000)⟩⟩, ⟨.polynomial 40, [81, 12, 76], ⟨158, true, (345357/1000000)⟩⟩, ⟨.polynomial 41, [31, 28, 76], ⟨169, true, (6697/20000)⟩⟩]
def state73 : List Endpoint := [⟨169, true, (6697/20000)⟩, ⟨158, true, (345357/1000000)⟩, ⟨149, true, (82567/250000)⟩, ⟨145, true, (344041/1000000)⟩, ⟨139, true, (98199/250000)⟩, ⟨234, true, (38991/125000)⟩, ⟨69, true, (348217/1000000)⟩, ⟨58, true, (403963/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 69, [78, 29, 52], ⟨189, true, (163229/500000)⟩⟩, ⟨.polynomial 62, [109, 98, 108, 6, 74], ⟨24, true, (22337/100000)⟩⟩, ⟨.polynomial 2, [15, 101, 107, 7, 78], ⟨346, true, (125939/1000000)⟩⟩, ⟨.polynomial 64, [1, 89, 13, 64, 74], ⟨48, true, (16971/125000)⟩⟩, ⟨.polynomial 44, [9, 7, 101, 99, 43], ⟨245, true, (487/2000)⟩⟩, ⟨.polynomial 45, [10, 7, 102, 97, 44], ⟨249, true, (134443/500000)⟩⟩, ⟨.polynomial 46, [113, 10, 107, 46, 76], ⟨13, true, (22773/200000)⟩⟩, ⟨.polynomial 70, [114, 6, 108, 19, 77], ⟨18, true, (95229/1000000)⟩⟩]
def state74 : List Endpoint := [⟨18, true, (95229/1000000)⟩, ⟨13, true, (22773/200000)⟩, ⟨249, true, (134443/500000)⟩, ⟨245, true, (487/2000)⟩, ⟨48, true, (16971/125000)⟩, ⟨346, true, (125939/1000000)⟩, ⟨24, true, (22337/100000)⟩, ⟨189, true, (163229/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨18, true, (95229/1000000)⟩, ⟨13, true, (22773/200000)⟩, ⟨249, true, (134443/500000)⟩, ⟨245, true, (487/2000)⟩, ⟨48, true, (16971/125000)⟩, ⟨346, true, (125939/1000000)⟩, ⟨169, true, (6697/20000)⟩, ⟨158, true, (345357/1000000)⟩, ⟨149, true, (82567/250000)⟩, ⟨145, true, (344041/1000000)⟩, ⟨139, true, (98199/250000)⟩, ⟨234, true, (38991/125000)⟩, ⟨69, true, (348217/1000000)⟩, ⟨58, true, (403963/1000000)⟩, ⟨56, true, (91681/250000)⟩, ⟨47, false, (438959/1000000)⟩, ⟨45, true, (182267/500000)⟩, ⟨35, true, (227959/500000)⟩, ⟨34, true, (274987/1000000)⟩, ⟨457, true, (158041/1000000)⟩, ⟨137, false, (100611/250000)⟩, ⟨367, true, (14287/125000)⟩, ⟨127, true, (12713/100000)⟩, ⟨67, true, (162217/1000000)⟩, ⟨378, true, (95951/1000000)⟩, ⟨237, true, (327371/1000000)⟩, ⟨78, true, (75803/500000)⟩, ⟨126, true, (51879/500000)⟩, ⟨17, false, (76293/250000)⟩, ⟨179, true, (127679/1000000)⟩, ⟨689, true, (193573/1000000)⟩, ⟨678, true, (14041/100000)⟩, ⟨469, true, (224179/1000000)⟩, ⟨146, true, (253139/1000000)⟩, ⟨456, true, (200953/1000000)⟩, ⟨269, false, (15967/40000)⟩, ⟨134, false, (655991/1000000)⟩, ⟨269, true, (2028/15625)⟩, ⟨256, true, (128457/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨238, false, (249/1000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 42, 43, 44, 46, 47, 57, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 47, [1, 59, 77, 69, 20], ⟨14, true, (12439/100000)⟩⟩, ⟨.polynomial 48, [70, 30, 11, 60, 46], ⟨137, true, (157613/1000000)⟩⟩, ⟨.polynomial 65, [82, 40, 16, 76, 46], ⟨356, true, (186137/1000000)⟩⟩, ⟨.polynomial 8, [83, 40, 15, 77, 47], ⟨369, true, (179683/1000000)⟩⟩, ⟨.polynomial 49, [25, 82, 57, 21, 0, 83, 46], ⟨379, true, (107557/1000000)⟩⟩, ⟨.polynomial 66, [36, 83, 35, 84, 58, 18, 47], ⟨789, true, (105843/1000000)⟩⟩, ⟨.polynomial 50, [17, 18, 73, 87, 8, 86, 56], ⟨46, true, (198809/1000000)⟩⟩, ⟨.polynomial 51, [77, 34, 16, 81, 73, 78, 43], ⟨256, true, (128479/1000000)⟩⟩]
def state75 : List Endpoint := [⟨256, true, (128479/1000000)⟩, ⟨46, true, (198809/1000000)⟩, ⟨789, true, (105843/1000000)⟩, ⟨379, true, (107557/1000000)⟩, ⟨369, true, (179683/1000000)⟩, ⟨356, true, (186137/1000000)⟩, ⟨137, true, (157613/1000000)⟩, ⟨14, true, (12439/100000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 52, [16, 82, 18, 79, 75, 35, 44], ⟨269, true, (129851/1000000)⟩⟩, ⟨.polynomial 11, [62, 18, 64, 42, 65, 68, 54], ⟨567, true, (27879/250000)⟩⟩, ⟨.polynomial 53, [9, 63, 69, 22, 87, 42, 51], ⟨47, true, (113523/1000000)⟩⟩, ⟨.polynomial 71, [27, 64, 45, 86, 4, 66, 53], ⟨479, true, (109623/1000000)⟩⟩, ⟨.polynomial 56, [1, 91, 31], ⟨45, true, (91141/250000)⟩⟩, ⟨.polynomial 57, [28, 41, 72], ⟨14, false, (651131/1000000)⟩⟩, ⟨.polynomial 58, [3, 89, 2], ⟨49, true, (158073/500000)⟩⟩, ⟨.polynomial 68, [41, 90, 9], ⟨89, true, (350449/1000000)⟩⟩]
def state76 : List Endpoint := [⟨89, true, (350449/1000000)⟩, ⟨49, true, (158073/500000)⟩, ⟨14, false, (651131/1000000)⟩, ⟨45, true, (91141/250000)⟩, ⟨479, true, (109623/1000000)⟩, ⟨47, true, (113523/1000000)⟩, ⟨567, true, (27879/250000)⟩, ⟨269, true, (129851/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 13, [90, 87, 21], ⟨234, true, (311939/1000000)⟩⟩, ⟨.polynomial 14, [91, 9, 14], ⟨235, true, (6369/15625)⟩⟩, ⟨.polynomial 15, [92, 9, 14], ⟨239, true, (201267/500000)⟩⟩, ⟨.polynomial 16, [17, 14, 48], ⟨139, true, (392849/1000000)⟩⟩, ⟨.polynomial 17, [26, 55], ⟨129, true, (204191/1000000)⟩⟩, ⟨.polynomial 18, [3, 64], ⟨258, true, (308401/1000000)⟩⟩, ⟨.polynomial 72, [47, 65], ⟨278, true, (30961/125000)⟩⟩, ⟨.polynomial 60, [4, 66], ⟨289, true, (76139/250000)⟩⟩]
def state77 : List Endpoint := [⟨289, true, (76139/250000)⟩, ⟨278, true, (30961/125000)⟩, ⟨258, true, (308401/1000000)⟩, ⟨129, true, (204191/1000000)⟩, ⟨139, true, (392849/1000000)⟩, ⟨239, true, (201267/500000)⟩, ⟨235, true, (6369/15625)⟩, ⟨234, true, (311939/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 20, [7], ⟨123, true, (311939/1000000)⟩⟩, ⟨.polynomial 21, [34], ⟨134, false, (655959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [78, 100, 106, 107, 44, 9], ⟨346, true, (62971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [79, 101, 107, 108, 14, 30, 97], ⟨456, true, (10049/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [80, 102, 108, 109, 27, 100, 97], ⟨146, true, (253149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,9, false⟩, [81, 103, 109, 110, 14, 31, 96], ⟨469, true, (112107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,8, true⟩, [82, 104, 110, 111, 43, 8, 95], ⟨568, true, (102973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [83, 105, 111, 112, 108, 53, 29], ⟨167, true, (28547/250000)⟩⟩]
def state78 : List Endpoint := [⟨167, true, (28547/250000)⟩, ⟨568, true, (102973/500000)⟩, ⟨469, true, (112107/500000)⟩, ⟨146, true, (253149/1000000)⟩, ⟨456, true, (10049/50000)⟩, ⟨346, true, (62971/500000)⟩, ⟨134, false, (655959/1000000)⟩, ⟨123, true, (311939/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨167, true, (28547/250000)⟩, ⟨568, true, (102973/500000)⟩, ⟨469, true, (112107/500000)⟩, ⟨146, true, (253149/1000000)⟩, ⟨456, true, (10049/50000)⟩, ⟨346, true, (62971/500000)⟩, ⟨134, false, (655959/1000000)⟩, ⟨123, true, (311939/1000000)⟩, ⟨289, true, (76139/250000)⟩, ⟨278, true, (30961/125000)⟩, ⟨129, true, (204191/1000000)⟩, ⟨139, true, (392849/1000000)⟩, ⟨89, true, (350449/1000000)⟩, ⟨14, false, (651131/1000000)⟩, ⟨479, true, (109623/1000000)⟩, ⟨47, true, (113523/1000000)⟩, ⟨567, true, (27879/250000)⟩, ⟨269, true, (129851/1000000)⟩, ⟨256, true, (128479/1000000)⟩, ⟨46, true, (198809/1000000)⟩, ⟨379, true, (107557/1000000)⟩, ⟨369, true, (179683/1000000)⟩, ⟨356, true, (186137/1000000)⟩, ⟨14, true, (12439/100000)⟩, ⟨18, true, (95229/1000000)⟩, ⟨13, true, (22773/200000)⟩, ⟨48, true, (16971/125000)⟩, ⟨169, true, (6697/20000)⟩, ⟨158, true, (345357/1000000)⟩, ⟨145, true, (344041/1000000)⟩, ⟨69, true, (348217/1000000)⟩, ⟨58, true, (403963/1000000)⟩, ⟨35, true, (227959/500000)⟩, ⟨34, true, (274987/1000000)⟩, ⟨457, true, (158041/1000000)⟩, ⟨67, true, (162217/1000000)⟩, ⟨378, true, (95951/1000000)⟩, ⟨78, true, (75803/500000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 36, 38, 39, 41, 44, 45, 49, 50, 51, 55, 56, 58, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 7,8, true⟩, [50, 71, 77, 78, 37, 9, 36], ⟨678, true, (140453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [51, 72, 78, 79, 13, 9, 61], ⟨689, true, (96819/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [43, 18, 37, 78, 75, 57, 29], ⟨179, true, (15961/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 8, 71, 74, 82, 28, 26], ⟨16, true, (100363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [53, 9, 72, 75, 11, 73], ⟨126, true, (103761/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 61, 62, 39, 38, 37, 30], ⟨37, true, (39033/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 62, 63, 40, 32, 37, 30], ⟨78, true, (151663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [50, 4, 21, 64, 26, 3, 37], ⟨67, true, (162249/1000000)⟩⟩]
def state79 : List Endpoint := [⟨67, true, (162249/1000000)⟩, ⟨78, true, (151663/1000000)⟩, ⟨37, true, (39033/200000)⟩, ⟨126, true, (103761/1000000)⟩, ⟨16, true, (100363/1000000)⟩, ⟨179, true, (15961/125000)⟩, ⟨689, true, (96819/500000)⟩, ⟨678, true, (140453/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,1, true⟩, [51, 5, 22, 65, 77, 18], ⟨127, true, (25429/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [52, 6, 23, 66, 75, 20], ⟨137, true, (39407/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [53, 7, 24, 67, 15, 71, 31], ⟨367, true, (114313/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [51, 62, 8, 11, 74, 33, 73], ⟨357, true, (167829/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [52, 63, 9, 12, 73, 57], ⟨137, false, (6288/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [53, 64, 10, 13, 42, 17, 71], ⟨457, true, (79027/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [54, 65, 11, 14, 42, 15, 66], ⟨578, true, (7969/50000)⟩⟩, ⟨.polynomial 27, [81, 28], ⟨34, true, (137503/500000)⟩⟩]
def state80 : List Endpoint := [⟨34, true, (137503/500000)⟩, ⟨578, true, (7969/50000)⟩, ⟨457, true, (79027/500000)⟩, ⟨137, false, (6288/15625)⟩, ⟨357, true, (167829/1000000)⟩, ⟨367, true, (114313/1000000)⟩, ⟨137, true, (39407/250000)⟩, ⟨127, true, (25429/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 30, [10, 92, 4], ⟨35, true, (227997/500000)⟩⟩, ⟨.polynomial 31, [32, 93, 3], ⟨45, true, (364577/1000000)⟩⟩, ⟨.polynomial 61, [94, 10, 34], ⟨56, true, (73353/200000)⟩⟩, ⟨.polynomial 32, [95, 12, 4], ⟨58, true, (404043/1000000)⟩⟩, ⟨.polynomial 33, [12, 92, 71], ⟨69, true, (348249/1000000)⟩⟩, ⟨.polynomial 35, [92, 89, 26], ⟨234, true, (155971/500000)⟩⟩, ⟨.polynomial 37, [12, 42, 19], ⟨139, true, (392873/1000000)⟩⟩, ⟨.polynomial 38, [9, 80, 79], ⟨145, true, (172027/500000)⟩⟩]
def state81 : List Endpoint := [⟨145, true, (172027/500000)⟩, ⟨139, true, (392873/1000000)⟩, ⟨234, true, (155971/500000)⟩, ⟨69, true, (348249/1000000)⟩, ⟨58, true, (404043/1000000)⟩, ⟨56, true, (73353/200000)⟩, ⟨45, true, (364577/1000000)⟩, ⟨35, true, (227997/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨145, true, (172027/500000)⟩, ⟨139, true, (392873/1000000)⟩, ⟨234, true, (155971/500000)⟩, ⟨69, true, (348249/1000000)⟩, ⟨58, true, (404043/1000000)⟩, ⟨56, true, (73353/200000)⟩, ⟨45, true, (364577/1000000)⟩, ⟨35, true, (227997/500000)⟩, ⟨34, true, (137503/500000)⟩, ⟨457, true, (79027/500000)⟩, ⟨137, false, (6288/15625)⟩, ⟨367, true, (114313/1000000)⟩, ⟨127, true, (25429/200000)⟩, ⟨67, true, (162249/1000000)⟩, ⟨78, true, (151663/1000000)⟩, ⟨37, true, (39033/200000)⟩, ⟨126, true, (103761/1000000)⟩, ⟨179, true, (15961/125000)⟩, ⟨689, true, (96819/500000)⟩, ⟨678, true, (140453/1000000)⟩, ⟨167, true, (28547/250000)⟩, ⟨469, true, (112107/500000)⟩, ⟨146, true, (253149/1000000)⟩, ⟨456, true, (10049/50000)⟩, ⟨134, false, (655959/1000000)⟩, ⟨123, true, (311939/1000000)⟩, ⟨479, true, (109623/1000000)⟩, ⟨269, true, (129851/1000000)⟩, ⟨256, true, (128479/1000000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨26, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 38, 41, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 39, [47, 26, 17], ⟨149, true, (330311/1000000)⟩⟩, ⟨.polynomial 41, [21, 18, 43], ⟨169, true, (83719/250000)⟩⟩, ⟨.polynomial 2, [10, 60, 66, 4, 43], ⟨346, true, (62973/500000)⟩⟩, ⟨.polynomial 45, [5, 2, 59, 54, 27], ⟨249, true, (134463/500000)⟩⟩, ⟨.polynomial 73, [60, 52, 33, 4, 42], ⟨148, true, (156929/1000000)⟩⟩, ⟨.polynomial 46, [71, 6, 65, 30, 42], ⟨13, true, (2847/25000)⟩⟩, ⟨.polynomial 47, [0, 53, 67, 59, 16], ⟨14, true, (124397/1000000)⟩⟩, ⟨.polynomial 48, [60, 24, 8, 54, 41], ⟨137, true, (2463/15625)⟩⟩]
def state82 : List Endpoint := [⟨137, true, (2463/15625)⟩, ⟨14, true, (124397/1000000)⟩, ⟨13, true, (2847/25000)⟩, ⟨148, true, (156929/1000000)⟩, ⟨249, true, (134463/500000)⟩, ⟨346, true, (62973/500000)⟩, ⟨169, true, (83719/250000)⟩, ⟨149, true, (330311/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 65, [72, 36, 13, 66, 41], ⟨356, true, (186161/1000000)⟩⟩, ⟨.polynomial 8, [73, 36, 12, 67, 42], ⟨369, true, (179717/1000000)⟩⟩, ⟨.polynomial 49, [21, 72, 52, 17, 0, 73, 42], ⟨379, true, (13447/125000)⟩⟩, ⟨.polynomial 66, [30, 73, 29, 74, 53, 15, 43], ⟨789, true, (10587/100000)⟩⟩, ⟨.polynomial 50, [14, 15, 63, 77, 8, 76, 51], ⟨46, true, (99417/500000)⟩⟩, ⟨.polynomial 51, [67, 29, 13, 71, 63, 68, 37], ⟨256, true, (16061/125000)⟩⟩, ⟨.polynomial 11, [56, 14, 57, 36, 58, 61, 48], ⟨567, true, (111519/1000000)⟩⟩, ⟨.polynomial 53, [8, 57, 62, 18, 76, 36, 46], ⟨47, true, (22707/200000)⟩⟩]
def state83 : List Endpoint := [⟨47, true, (22707/200000)⟩, ⟨567, true, (111519/1000000)⟩, ⟨256, true, (16061/125000)⟩, ⟨46, true, (99417/500000)⟩, ⟨789, true, (10587/100000)⟩, ⟨379, true, (13447/125000)⟩, ⟨369, true, (179717/1000000)⟩, ⟨356, true, (186161/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨47, true, (22707/200000)⟩, ⟨567, true, (111519/1000000)⟩, ⟨256, true, (16061/125000)⟩, ⟨46, true, (99417/500000)⟩, ⟨789, true, (10587/100000)⟩, ⟨379, true, (13447/125000)⟩, ⟨369, true, (179717/1000000)⟩, ⟨356, true, (186161/1000000)⟩, ⟨137, true, (2463/15625)⟩, ⟨14, true, (124397/1000000)⟩, ⟨13, true, (2847/25000)⟩, ⟨148, true, (156929/1000000)⟩, ⟨346, true, (62973/500000)⟩, ⟨169, true, (83719/250000)⟩, ⟨145, true, (172027/500000)⟩, ⟨45, true, (364577/1000000)⟩, ⟨34, true, (137503/500000)⟩, ⟨457, true, (79027/500000)⟩, ⟨127, true, (25429/200000)⟩, ⟨67, true, (162249/1000000)⟩, ⟨78, true, (151663/1000000)⟩, ⟨37, true, (39033/200000)⟩, ⟨179, true, (15961/125000)⟩, ⟨456, true, (10049/50000)⟩, ⟨248, true, (1/5)⟩, ⟨579, false, (3262/15625)⟩, ⟨169, false, (570819/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 22, 24, 25, 28, 29, 30, 31, 33, 39, 45, 46, 47, 48, 50, 51, 52, 56, 57, 58, 59, 61, 62, 63, 65, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 71, [15, 33, 23, 44, 3, 34, 27], ⟨479, true, (27409/250000)⟩⟩, ⟨.polynomial 74, [22, 45, 6], ⟨39, true, (395741/1000000)⟩⟩, ⟨.polynomial 58, [2, 46, 1], ⟨49, true, (316171/1000000)⟩⟩, ⟨.polynomial 75, [50, 22, 4], ⟨56, true, (22923/62500)⟩⟩, ⟨.polynomial 68, [24, 48, 8], ⟨89, true, (350533/1000000)⟩⟩, ⟨.polynomial 13, [48, 45, 17], ⟨234, true, (155973/500000)⟩⟩, ⟨.polynomial 14, [49, 8, 13], ⟨235, true, (407649/1000000)⟩⟩, ⟨.polynomial 76, [44, 6, 29], ⟨149, true, (82581/250000)⟩⟩]
def state84 : List Endpoint := [⟨149, true, (82581/250000)⟩, ⟨235, true, (407649/1000000)⟩, ⟨234, true, (155973/500000)⟩, ⟨89, true, (350533/1000000)⟩, ⟨56, true, (22923/62500)⟩, ⟨49, true, (316171/1000000)⟩, ⟨39, true, (395741/1000000)⟩, ⟨479, true, (27409/250000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 20, [2], ⟨123, true, (155973/500000)⟩⟩, ⟨.polynomial 21, [23], ⟨134, false, (327973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [42, 53, 58, 59, 26, 4], ⟨346, true, (125947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [43, 54, 59, 60, 57, 29, 19], ⟨167, true, (22839/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 13, 31, 59, 57, 47, 25], ⟨179, true, (31923/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 2, 53, 56, 63, 23, 22], ⟨16, true, (50183/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [45, 3, 54, 57, 5, 55], ⟨126, true, (51881/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 51, 52, 32, 9, 8, 6], ⟨237, true, (327409/1000000)⟩⟩]
def state85 : List Endpoint := [⟨237, true, (327409/1000000)⟩, ⟨126, true, (51881/500000)⟩, ⟨16, true, (50183/500000)⟩, ⟨179, true, (31923/250000)⟩, ⟨167, true, (22839/200000)⟩, ⟨346, true, (125947/1000000)⟩, ⟨134, false, (327973/500000)⟩, ⟨123, true, (155973/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [45, 52, 53, 33, 56, 18, 1], ⟨267, true, (101689/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [45, 4, 16, 54, 6, 55, 23], ⟨367, true, (1429/12500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [44, 51, 5, 6, 56, 48], ⟨137, false, (201213/500000)⟩⟩]
def state86 : List Endpoint := [⟨137, false, (201213/500000)⟩, ⟨367, true, (1429/12500)⟩, ⟨267, true, (101689/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-395741/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-350533/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-316171/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-155973/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-1/5),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((327973/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-156929/1000000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-82581/250000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-83719/250000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-50183/500000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-327409/1000000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5]), ((201213/500000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-13447/125000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-101689/1000000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-22923/62500),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-186161/1000000),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor40 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation44
def terms : SignedPoly := earSupportTerms (9,7,6,3,5) true (1803649/1562500)
end CoordinateRelation44
def factor44 : Polynomial := [((-1477449/1562500),[4, 13]), ((1477449/1562500),[2, 13]), ((1477449/1562500),[12]), ((3262/15625),[2]), ((-1803649/1562500),[8]), ((1803649/1562500),[4, 9]), ((-1803649/1562500),[2, 9])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (395741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((395741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (350533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((350533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (316171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((316171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨234, true, (155973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((155973/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (327973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((327973/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (156929/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((156929/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (82581/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((82581/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (83719/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((83719/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (50183/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((50183/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (327409/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((327409/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, false, (201213/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,7)) ≤ (((201213/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (13447/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((13447/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (101689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((101689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (22923/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((22923/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (186161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((186161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation43.terms (by simpa [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 9 7 6 3 5 true (3049/10000) (3381/10000) (2157/5000) (1803649/1562500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (9,7,6) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨679, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,6,3) true (3381/10000) (1429/12500) (by decide) (by decide +kernel) (by norm_num) (hb (⟨367, true, (1429/12500)⟩) (by decide +kernel)))
      (square_floor hs (6,3,5) true (2157/5000) (186161/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨356, true, (186161/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.terms) hs (by decide +kernel) hr
    have hU := hb (⟨579, false, (3262/15625)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,7,9)) ≤ (((3262/15625):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor44
    norm_num [CoordinateRelation44.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((370523/1000000),(434479/1000000)), ((191391/1000000),(551/2500)), ((749177/1000000),(103951/125000)), ((124931/200000),(661861/1000000)), ((749177/1000000),(103951/125000)), ((792483/1000000),(830747/1000000)), ((59893/125000),(63571/125000)), ((134607/1000000),(15937/100000)), ((264619/1000000),(445637/1000000)), ((310539/500000),(220/251)), ((439031/500000),1), ((134607/1000000),(54839/125000)), ((191391/1000000),(42561/125000)), ((481397/500000),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((13867/20000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,13,true,(57871/100000)⟩, ⟨3,13,true,(578877/1000000)⟩, ⟨4,13,true,(13867/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((450339/1000000),(85861/125000)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(114549/200000)), ((45951/250000),(31657/55000)), ((13867/20000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(45951/250000)⟩, ⟨6,11,true,(134259/1000000)⟩, ⟨7,3,true,(450339/1000000)⟩, ⟨8,10,true,(33563/62500)⟩, ⟨9,2,false,(874703/1000000)⟩, ⟨9,10,true,(387173/500000)⟩, ⟨10,3,false,(85861/125000)⟩, ⟨11,11,false,(114549/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((450339/1000000),(85861/125000)), ((23343/55000),(220/251)), ((151977/250000),(865741/1000000)), ((20267/100000),(631281/1000000)), ((134607/1000000),(279413/500000)), ((31/251),(220/251)), ((14809/31250),(220/251)), ((387173/500000),1), ((134259/1000000),(114549/200000)), ((45951/250000),(31657/55000)), ((423769/500000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(423769/500000)⟩, ⟨13,5,false,(865741/1000000)⟩, ⟨14,7,true,(134607/1000000)⟩, ⟨15,7,false,(655733/1000000)⟩, ⟨16,6,true,(20267/100000)⟩, ⟨17,6,false,(631281/1000000)⟩, ⟨17,7,false,(279413/500000)⟩, ⟨18,9,true,(14809/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((450339/1000000),(85861/125000)), ((23343/55000),(220/251)), ((151977/250000),(865741/1000000)), ((150217/500000),(631281/1000000)), ((134607/1000000),(231407/500000)), ((264619/1000000),(63329/125000)), ((310539/500000),(220/251)), ((387173/500000),1), ((134259/1000000),(114549/200000)), ((45951/250000),(31657/55000)), ((423769/500000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(46949/250000)⟩, ⟨20,8,false,(107593/125000)⟩, ⟨21,8,false,(312689/500000)⟩, ⟨22,6,true,(150217/500000)⟩, ⟨23,8,false,(63329/125000)⟩, ⟨24,9,true,(310539/500000)⟩, ⟨25,7,false,(231407/500000)⟩, ⟨26,8,true,(264619/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(551/2500)), ((312633/500000),(874703/1000000)), ((124931/200000),(85861/125000)), ((23343/55000),(220/251)), ((124931/200000),(865741/1000000)), ((59893/125000),(63571/125000)), ((134607/1000000),(15937/100000)), ((264619/1000000),(63329/125000)), ((310539/500000),(220/251)), ((387173/500000),1), ((134259/1000000),(114549/200000)), ((45951/250000),(31657/55000)), ((423769/500000),1)]
def cutGroup4 : List Cut := [⟨27,6,false,(63571/125000)⟩, ⟨27,7,false,(135783/500000)⟩, ⟨28,1,false,(551/2500)⟩, ⟨28,3,true,(124931/200000)⟩, ⟨28,6,true,(59893/125000)⟩, ⟨28,7,false,(15937/100000)⟩, ⟨29,2,true,(312633/500000)⟩, ⟨30,5,true,(124931/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(551/2500)), ((312633/500000),(103951/125000)), ((124931/200000),(85861/125000)), ((53947/125000),(103951/125000)), ((124931/200000),(856439/1000000)), ((59893/125000),(63571/125000)), ((134607/1000000),(15937/100000)), ((264619/1000000),(63329/125000)), ((310539/500000),(220/251)), ((387173/500000),1), ((134607/1000000),(54839/125000)), ((191391/1000000),(31657/55000)), ((423769/500000),1)]
def cutGroup5 : List Cut := [⟨31,4,false,(874703/1000000)⟩, ⟨32,11,true,(134607/1000000)⟩, ⟨33,2,false,(103951/125000)⟩, ⟨33,11,false,(54839/125000)⟩, ⟨34,4,false,(103951/125000)⟩, ⟨35,4,true,(53947/125000)⟩, ⟨36,5,false,(856439/1000000)⟩, ⟨37,12,true,(191391/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((370523/1000000),(434479/1000000)), ((191391/1000000),(551/2500)), ((691353/1000000),(103951/125000)), ((124931/200000),(661861/1000000)), ((749177/1000000),(103951/125000)), ((792483/1000000),(856439/1000000)), ((59893/125000),(63571/125000)), ((134607/1000000),(15937/100000)), ((264619/1000000),(63329/125000)), ((310539/500000),(220/251)), ((439031/500000),1), ((134607/1000000),(54839/125000)), ((191391/1000000),(31657/55000)), ((423769/500000),1)]
def cutGroup6 : List Cut := [⟨38,0,false,(434479/1000000)⟩, ⟨38,1,true,(191391/1000000)⟩, ⟨38,5,true,(792483/1000000)⟩, ⟨39,2,true,(691353/1000000)⟩, ⟨40,4,true,(124931/200000)⟩, ⟨41,10,true,(439031/500000)⟩, ⟨42,3,false,(661861/1000000)⟩, ⟨42,4,true,(749177/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨42,5,false,(830747/1000000)⟩, ⟨42,12,false,(42561/125000)⟩, ⟨42,13,true,(481397/500000)⟩, ⟨43,2,true,(749177/1000000)⟩, ⟨44,8,false,(445637/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact coordinate_false p hs hstate86

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmmmm
