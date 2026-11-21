module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/FS route BoundsRmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (6,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨589, false, (1990252117/2772044000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (1990252117/2772044000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((1990252117/2772044000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(-1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 62, 38], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 0, [18, 63, 58], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [66, 53, 65, 56, 17], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [67, 53, 64, 60, 14], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [72, 41, 68, 51, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 4, [70, 41, 1, 47, 21], ⟨346, true, (105703/1000000)⟩⟩, ⟨.polynomial 5, [70, 42, 2, 45, 22], ⟨356, true, (82091/500000)⟩⟩, ⟨.polynomial 6, [56, 47, 54, 49, 15], ⟨138, true, (99119/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (99119/1000000)⟩, ⟨356, true, (82091/500000)⟩, ⟨346, true, (105703/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨356, false, (100899/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [72, 31, 64, 1, 7], ⟨357, true, (23117/200000)⟩⟩, ⟨.polynomial 8, [66, 46, 64, 2, 26], ⟨568, true, (399/2500)⟩⟩, ⟨.polynomial 9, [66, 0, 65, 33, 9], ⟨578, true, (114967/1000000)⟩⟩, ⟨.polynomial 10, [74, 42, 8, 53, 15], ⟨14, true, (70507/500000)⟩⟩, ⟨.polynomial 11, [8, 38, 69, 48, 10], ⟨16, true, (4341/40000)⟩⟩, ⟨.polynomial 12, [8, 42, 68, 53, 26], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [56, 71, 50, 74, 8, 11, 31], ⟨146, true, (177703/1000000)⟩⟩, ⟨.polynomial 14, [57, 71, 43, 79, 56, 12, 29], ⟨137, true, (82637/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (82637/500000)⟩, ⟨146, true, (177703/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨16, true, (4341/40000)⟩, ⟨14, true, (70507/500000)⟩, ⟨578, true, (114967/1000000)⟩, ⟨568, true, (399/2500)⟩, ⟨357, true, (23117/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [58, 66, 1, 11, 52, 74, 25], ⟨346, true, (13727/125000)⟩⟩, ⟨.polynomial 16, [56, 67, 43, 12, 53, 72, 26], ⟨356, true, (43537/250000)⟩⟩, ⟨.polynomial 17, [77, 10, 68, 60, 76, 54, 34], ⟨468, true, (56543/500000)⟩⟩, ⟨.polynomial 18, [76, 11, 69, 58, 74, 55, 35], ⟨568, true, (99749/500000)⟩⟩, ⟨.polynomial 19, [77, 48, 43, 8, 76, 5, 22], ⟨67, true, (1509/15625)⟩⟩, ⟨.polynomial 20, [18, 48, 73, 51, 76, 49, 22], ⟨47, true, (29939/250000)⟩⟩, ⟨.polynomial 21, [8, 9, 77, 58, 17, 48, 39], ⟨168, true, (4667/40000)⟩⟩, ⟨.polynomial 22, [52, 76, 78, 51, 81, 48, 37], ⟨178, true, (71839/500000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (71839/500000)⟩, ⟨168, true, (4667/40000)⟩, ⟨47, true, (29939/250000)⟩, ⟨67, true, (1509/15625)⟩, ⟨568, true, (99749/500000)⟩, ⟨468, true, (56543/500000)⟩, ⟨356, true, (43537/250000)⟩, ⟨346, true, (13727/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [10, 3, 79, 59, 19, 47, 41], ⟨678, true, (94717/1000000)⟩⟩, ⟨.polynomial 24, [21, 84, 8], ⟨34, true, (61211/200000)⟩⟩, ⟨.polynomial 25, [22, 13, 62], ⟨13, true, (76191/250000)⟩⟩, ⟨.polynomial 26, [23, 6, 62], ⟨37, true, (58563/200000)⟩⟩, ⟨.polynomial 27, [6, 84, 58], ⟨45, true, (76439/250000)⟩⟩, ⟨.polynomial 28, [88, 79, 10], ⟨48, true, (149543/500000)⟩⟩, ⟨.polynomial 29, [86, 9, 53], ⟨56, true, (17661/62500)⟩⟩, ⟨.polynomial 30, [42, 81, 11], ⟨56, false, (583997/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, false, (583997/1000000)⟩, ⟨56, true, (17661/62500)⟩, ⟨48, true, (149543/500000)⟩, ⟨45, true, (76439/250000)⟩, ⟨37, true, (58563/200000)⟩, ⟨13, true, (76191/250000)⟩, ⟨34, true, (61211/200000)⟩, ⟨678, true, (94717/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [19, 82, 9], ⟨18, true, (1591/5000)⟩⟩, ⟨.polynomial 32, [12, 83, 8], ⟨78, true, (284293/1000000)⟩⟩, ⟨.polynomial 33, [59, 23, 10], ⟨158, true, (70329/200000)⟩⟩, ⟨.polynomial 34, [57, 3], ⟨59, true, (7483/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 19, 95, 32, 89, 20, 64], ⟨167, true, (6313/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [54, 19, 6, 33, 10, 34], ⟨16, true, (13869/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 20, 7, 34, 8, 78, 67], ⟨468, true, (66973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [56, 30, 95, 11, 58, 46], ⟨237, false, (630949/1000000)⟩⟩]
def state4 : List Endpoint := [⟨237, false, (630949/1000000)⟩, ⟨468, true, (66973/500000)⟩, ⟨16, true, (13869/125000)⟩, ⟨167, true, (6313/62500)⟩, ⟨59, true, (7483/62500)⟩, ⟨158, true, (70329/200000)⟩, ⟨78, true, (284293/1000000)⟩, ⟨18, true, (1591/5000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, false, (630949/1000000)⟩, ⟨468, true, (66973/500000)⟩, ⟨16, true, (13869/125000)⟩, ⟨167, true, (6313/62500)⟩, ⟨59, true, (7483/62500)⟩, ⟨158, true, (70329/200000)⟩, ⟨78, true, (284293/1000000)⟩, ⟨18, true, (1591/5000)⟩, ⟨56, false, (583997/1000000)⟩, ⟨56, true, (17661/62500)⟩, ⟨48, true, (149543/500000)⟩, ⟨45, true, (76439/250000)⟩, ⟨13, true, (76191/250000)⟩, ⟨34, true, (61211/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨168, true, (4667/40000)⟩, ⟨67, true, (1509/15625)⟩, ⟨356, true, (43537/250000)⟩, ⟨346, true, (13727/125000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨589, false, (1990252117/2772044000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 22, 23, 26, 32, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 68, 69, 70, 72, 73, 74, 75, 76, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 95, 96, 99, 104, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [39, 55, 2, 22, 68, 19, 5], ⟨568, true, (110731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [40, 56, 3, 23, 7, 52, 15], ⟨678, true, (63941/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [10, 47, 18, 71, 12, 51, 3], ⟨478, true, (132339/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [11, 48, 19, 72, 71, 2], ⟨578, true, (18223/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [38, 3, 69, 13, 75, 25], ⟨36, true, (104973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [39, 4, 70, 14, 39], ⟨56, false, (562033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [40, 5, 71, 15, 46, 25], ⟨356, false, (93883/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,1, true⟩, [41, 6, 72, 16, 42, 32], ⟨156, false, (2203/3125)⟩⟩]
def state5 : List Endpoint := [⟨156, false, (2203/3125)⟩, ⟨356, false, (93883/200000)⟩, ⟨56, false, (562033/1000000)⟩, ⟨36, true, (104973/1000000)⟩, ⟨578, true, (18223/125000)⟩, ⟨478, true, (132339/1000000)⟩, ⟨678, true, (63941/500000)⟩, ⟨568, true, (110731/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 5,9, true⟩, [42, 7, 73, 17, 41, 32], ⟨569, false, (627143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [43, 5, 15, 78, 43], ⟨78, false, (637711/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 8, 75, 26, 84, 74, 73], ⟨236, true, (961/8000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [11, 65, 73, 0, 84, 23, 78], ⟨16, true, (124213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [38, 59, 60, 62, 25, 83, 24], ⟨37, true, (367863/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 60, 61, 63, 83, 22, 1], ⟨67, true, (64337/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 61, 62, 64, 24, 82, 21], ⟨78, true, (182991/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 62, 63, 65, 33, 32, 70], ⟨367, true, (27207/250000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (27207/250000)⟩, ⟨78, true, (182991/500000)⟩, ⟨67, true, (64337/500000)⟩, ⟨37, true, (367863/1000000)⟩, ⟨16, true, (124213/1000000)⟩, ⟨236, true, (961/8000)⟩, ⟨78, false, (637711/1000000)⟩, ⟨569, false, (627143/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [42, 63, 64, 66, 73, 35, 36], ⟨378, true, (94751/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 20, 62, 64, 76, 75, 35], ⟨347, true, (479/3125)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [9, 60, 61, 63, 41, 6, 84], ⟨17, true, (6239/62500)⟩⟩, ⟨.polynomial 35, [14, 89, 37], ⟨34, true, (307789/1000000)⟩⟩, ⟨.polynomial 36, [15, 8, 75], ⟨13, true, (161093/500000)⟩⟩, ⟨.polynomial 37, [91, 86, 22], ⟨48, true, (159973/500000)⟩⟩, ⟨.polynomial 38, [91, 8, 67], ⟨56, true, (157337/500000)⟩⟩, ⟨.polynomial 39, [57, 0, 88], ⟨568, false, (468821/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, false, (468821/1000000)⟩, ⟨56, true, (157337/500000)⟩, ⟨48, true, (159973/500000)⟩, ⟨13, true, (161093/500000)⟩, ⟨34, true, (307789/1000000)⟩, ⟨17, true, (6239/62500)⟩, ⟨347, true, (479/3125)⟩, ⟨378, true, (94751/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [12, 89, 39], ⟨18, true, (5217/15625)⟩⟩, ⟨.polynomial 41, [14, 87, 9], ⟨237, true, (321953/1000000)⟩⟩, ⟨.polynomial 42, [73, 71, 29], ⟨156, true, (8969/31250)⟩⟩, ⟨.polynomial 43, [74, 23, 41], ⟨158, true, (191231/500000)⟩⟩, ⟨.polynomial 1, [99, 94, 7, 32, 66], ⟨15, true, (15357/125000)⟩⟩, ⟨.polynomial 2, [100, 94, 50, 6, 63], ⟨36, true, (27133/250000)⟩⟩, ⟨.polynomial 3, [104, 49, 101, 93, 61], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 4, [11, 86, 1, 89, 70], ⟨346, true, (28291/250000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (28291/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (27133/250000)⟩, ⟨15, true, (15357/125000)⟩, ⟨158, true, (191231/500000)⟩, ⟨156, true, (8969/31250)⟩, ⟨237, true, (321953/1000000)⟩, ⟨18, true, (5217/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (28291/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (27133/250000)⟩, ⟨15, true, (15357/125000)⟩, ⟨158, true, (191231/500000)⟩, ⟨156, true, (8969/31250)⟩, ⟨237, true, (321953/1000000)⟩, ⟨18, true, (5217/15625)⟩, ⟨568, false, (468821/1000000)⟩, ⟨56, true, (157337/500000)⟩, ⟨48, true, (159973/500000)⟩, ⟨17, true, (6239/62500)⟩, ⟨347, true, (479/3125)⟩, ⟨378, true, (94751/1000000)⟩, ⟨78, true, (182991/500000)⟩, ⟨67, true, (64337/500000)⟩, ⟨37, true, (367863/1000000)⟩, ⟨356, false, (93883/200000)⟩, ⟨56, false, (562033/1000000)⟩, ⟨478, true, (132339/1000000)⟩, ⟨568, true, (110731/500000)⟩, ⟨45, true, (76439/250000)⟩, ⟨168, true, (4667/40000)⟩, ⟨356, true, (43537/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 25, 26, 29, 31, 43, 47, 49, 51, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [53, 51, 24, 52, 17], ⟨138, true, (20689/200000)⟩⟩, ⟨.polynomial 7, [67, 45, 65, 24, 19], ⟨357, true, (143653/1000000)⟩⟩, ⟨.polynomial 9, [66, 22, 65, 46, 20], ⟨578, true, (75741/500000)⟩⟩, ⟨.polynomial 45, [12, 25, 64, 8, 11], ⟨16, true, (67623/500000)⟩⟩, ⟨.polynomial 12, [5, 52, 67, 58, 39], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 46, [15, 9, 12, 53, 38], ⟨148, true, (43759/250000)⟩⟩, ⟨.polynomial 13, [61, 15, 58, 27, 6, 9, 45], ⟨146, true, (50169/250000)⟩⟩, ⟨.polynomial 14, [62, 71, 54, 73, 19, 10, 43], ⟨137, true, (35607/200000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (35607/200000)⟩, ⟨146, true, (50169/250000)⟩, ⟨148, true, (43759/250000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨16, true, (67623/500000)⟩, ⟨578, true, (75741/500000)⟩, ⟨357, true, (143653/1000000)⟩, ⟨138, true, (20689/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [60, 71, 59, 11, 7, 17, 47], ⟨168, true, (12381/100000)⟩⟩, ⟨.polynomial 15, [64, 70, 2, 10, 61, 19, 41], ⟨346, true, (58997/500000)⟩⟩, ⟨.polynomial 16, [63, 71, 15, 11, 62, 73, 42], ⟨356, true, (43851/250000)⟩⟩, ⟨.polynomial 20, [14, 30, 18, 60, 74, 58, 36], ⟨47, true, (133263/1000000)⟩⟩, ⟨.polynomial 22, [60, 23, 75, 59, 22, 58, 48], ⟨178, true, (37529/250000)⟩⟩, ⟨.polynomial 24, [15, 78, 3], ⟨34, true, (159763/500000)⟩⟩, ⟨.polynomial 25, [16, 10, 66], ⟨13, true, (168389/500000)⟩⟩, ⟨.polynomial 27, [3, 79, 64], ⟨45, true, (319263/1000000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (319263/1000000)⟩, ⟨13, true, (168389/500000)⟩, ⟨34, true, (159763/500000)⟩, ⟨178, true, (37529/250000)⟩, ⟨47, true, (133263/1000000)⟩, ⟨356, true, (43851/250000)⟩, ⟨346, true, (58997/500000)⟩, ⟨168, true, (12381/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [12, 77, 7], ⟨18, true, (44007/125000)⟩⟩, ⟨.polynomial 33, [63, 14, 4], ⟨158, true, (197299/500000)⟩⟩, ⟨.polynomial 34, [61, 36], ⟨59, true, (62859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [59, 9, 84, 21, 30, 11, 66], ⟨167, true, (103381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [59, 9, 29, 22, 5, 23], ⟨16, true, (3403/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [60, 19, 85, 37, 22, 54], ⟨78, false, (314733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [60, 74, 1, 24, 32, 76, 16], ⟨468, true, (138469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [61, 75, 2, 25, 57, 51], ⟨156, false, (701851/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, false, (701851/1000000)⟩, ⟨468, true, (138469/1000000)⟩, ⟨78, false, (314733/500000)⟩, ⟨16, true, (3403/25000)⟩, ⟨167, true, (103381/1000000)⟩, ⟨59, true, (62859/500000)⟩, ⟨158, true, (197299/500000)⟩, ⟨18, true, (44007/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [62, 76, 3, 26, 87, 19, 6], ⟨568, true, (57653/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 77, 4, 27, 39, 38, 12], ⟨678, true, (5683/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [44, 70, 41, 90, 36, 74, 3], ⟨478, true, (34519/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 2, 88, 36, 93, 28], ⟨36, true, (54371/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [61, 3, 89, 37, 61], ⟨56, false, (552883/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [62, 4, 90, 38, 32, 12], ⟨16, true, (34857/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [63, 5, 91, 39, 69, 25], ⟨356, false, (27107/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 5, 92, 46, 99, 37, 91], ⟨236, true, (63413/500000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (63413/500000)⟩, ⟨356, false, (27107/62500)⟩, ⟨16, true, (34857/250000)⟩, ⟨56, false, (552883/1000000)⟩, ⟨36, true, (54371/500000)⟩, ⟨478, true, (34519/250000)⟩, ⟨678, true, (5683/40000)⟩, ⟨568, true, (57653/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (63413/500000)⟩, ⟨356, false, (27107/62500)⟩, ⟨16, true, (34857/250000)⟩, ⟨56, false, (552883/1000000)⟩, ⟨36, true, (54371/500000)⟩, ⟨478, true, (34519/250000)⟩, ⟨568, true, (57653/250000)⟩, ⟨156, false, (701851/1000000)⟩, ⟨468, true, (138469/1000000)⟩, ⟨167, true, (103381/1000000)⟩, ⟨59, true, (62859/500000)⟩, ⟨18, true, (44007/125000)⟩, ⟨45, true, (319263/1000000)⟩, ⟨13, true, (168389/500000)⟩, ⟨34, true, (159763/500000)⟩, ⟨356, true, (43851/250000)⟩, ⟨346, true, (58997/500000)⟩, ⟨168, true, (12381/100000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨138, true, (20689/200000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨15, true, (15357/125000)⟩, ⟨56, true, (157337/500000)⟩, ⟨48, true, (159973/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 16, 17, 18, 21, 22, 23, 27, 31, 33, 35, 41, 42, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [29, 49, 57, 0, 28, 26], ⟨569, false, (626163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [26, 46, 47, 49, 15, 66, 14], ⟨37, true, (382819/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 47, 48, 50, 66, 24, 4], ⟨67, true, (68159/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [28, 48, 49, 51, 26, 65, 14], ⟨78, true, (96393/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [29, 49, 50, 52, 20, 19, 55], ⟨367, true, (6897/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [30, 50, 51, 53, 58, 23, 24], ⟨378, true, (95461/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 15, 49, 51, 61, 60, 22], ⟨347, true, (159409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 47, 48, 50, 28, 9, 68], ⟨17, true, (104329/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (104329/1000000)⟩, ⟨347, true, (159409/1000000)⟩, ⟨378, true, (95461/1000000)⟩, ⟨367, true, (6897/62500)⟩, ⟨78, true, (96393/250000)⟩, ⟨67, true, (68159/500000)⟩, ⟨37, true, (382819/1000000)⟩, ⟨569, false, (626163/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [12, 10, 59], ⟨13, true, (34117/100000)⟩⟩, ⟨.polynomial 37, [73, 69, 17], ⟨48, true, (324469/1000000)⟩⟩, ⟨.polynomial 38, [73, 7, 53], ⟨56, true, (161159/500000)⟩⟩, ⟨.polynomial 39, [43, 0, 71], ⟨568, false, (461177/1000000)⟩⟩, ⟨.polynomial 40, [14, 72, 29], ⟨18, true, (178119/500000)⟩⟩, ⟨.polynomial 41, [13, 71, 8], ⟨237, true, (165089/500000)⟩⟩, ⟨.polynomial 42, [59, 57, 23], ⟨156, true, (289381/1000000)⟩⟩, ⟨.polynomial 1, [80, 76, 6, 25, 51], ⟨15, true, (63999/500000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (63999/500000)⟩, ⟨156, true, (289381/1000000)⟩, ⟨237, true, (165089/500000)⟩, ⟨18, true, (178119/500000)⟩, ⟨568, false, (461177/1000000)⟩, ⟨56, true, (161159/500000)⟩, ⟨48, true, (324469/1000000)⟩, ⟨13, true, (34117/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [81, 76, 36, 5, 48], ⟨36, true, (54797/500000)⟩⟩, ⟨.polynomial 3, [84, 35, 82, 76, 47], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 44, [70, 68, 36, 69, 19], ⟨138, true, (13997/125000)⟩⟩, ⟨.polynomial 7, [84, 62, 82, 34, 22], ⟨357, true, (146241/1000000)⟩⟩, ⟨.polynomial 9, [83, 26, 82, 63, 23], ⟨578, true, (19441/125000)⟩⟩, ⟨.polynomial 45, [10, 38, 81, 6, 9], ⟨16, true, (144887/1000000)⟩⟩, ⟨.polynomial 12, [4, 69, 84, 75, 56], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 13, [77, 12, 74, 35, 39, 7, 61], ⟨146, true, (10359/50000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (10359/50000)⟩, ⟨358, true, (1528/15625)⟩, ⟨16, true, (144887/1000000)⟩, ⟨578, true, (19441/125000)⟩, ⟨357, true, (146241/1000000)⟩, ⟨138, true, (13997/125000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (54797/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [78, 87, 70, 89, 17, 8, 59], ⟨137, true, (90157/500000)⟩⟩, ⟨.polynomial 47, [76, 87, 75, 9, 6, 14, 63], ⟨168, true, (25679/200000)⟩⟩, ⟨.polynomial 15, [80, 86, 2, 8, 77, 16, 57], ⟨346, true, (597/5000)⟩⟩, ⟨.polynomial 16, [79, 87, 12, 9, 78, 89, 58], ⟨356, true, (35143/200000)⟩⟩, ⟨.polynomial 20, [12, 33, 15, 76, 90, 74, 52], ⟨47, true, (5497/40000)⟩⟩, ⟨.polynomial 22, [76, 21, 91, 75, 19, 74, 64], ⟨178, true, (151333/1000000)⟩⟩, ⟨.polynomial 24, [13, 94, 3], ⟨34, true, (160997/500000)⟩⟩, ⟨.polynomial 48, [69, 94, 11], ⟨37, false, (318627/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, false, (318627/500000)⟩, ⟨34, true, (160997/500000)⟩, ⟨178, true, (151333/1000000)⟩, ⟨47, true, (5497/40000)⟩, ⟨356, true, (35143/200000)⟩, ⟨346, true, (597/5000)⟩, ⟨168, true, (25679/200000)⟩, ⟨137, true, (90157/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [15, 10, 83], ⟨13, true, (347481/1000000)⟩⟩, ⟨.polynomial 27, [4, 96, 81], ⟨45, true, (12937/40000)⟩⟩, ⟨.polynomial 31, [12, 94, 8], ⟨18, true, (183141/500000)⟩⟩, ⟨.polynomial 33, [80, 14, 5], ⟨158, true, (399861/1000000)⟩⟩, ⟨.polynomial 34, [78, 39], ⟨59, true, (128213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [76, 10, 101, 20, 29, 12, 83], ⟨167, true, (52143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [76, 18, 101, 36, 20, 70], ⟨78, false, (626877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [76, 90, 17, 22, 72, 66], ⟨156, false, (700441/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, false, (700441/1000000)⟩, ⟨78, false, (626877/1000000)⟩, ⟨167, true, (52143/500000)⟩, ⟨59, true, (128213/1000000)⟩, ⟨158, true, (399861/1000000)⟩, ⟨18, true, (183141/500000)⟩, ⟨45, true, (12937/40000)⟩, ⟨13, true, (347481/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, false, (700441/1000000)⟩, ⟨78, false, (626877/1000000)⟩, ⟨167, true, (52143/500000)⟩, ⟨59, true, (128213/1000000)⟩, ⟨158, true, (399861/1000000)⟩, ⟨18, true, (183141/500000)⟩, ⟨45, true, (12937/40000)⟩, ⟨13, true, (347481/1000000)⟩, ⟨37, false, (318627/500000)⟩, ⟨34, true, (160997/500000)⟩, ⟨178, true, (151333/1000000)⟩, ⟨356, true, (35143/200000)⟩, ⟨346, true, (597/5000)⟩, ⟨168, true, (25679/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨16, true, (144887/1000000)⟩, ⟨138, true, (13997/125000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (54797/500000)⟩, ⟨15, true, (63999/500000)⟩, ⟨237, true, (165089/500000)⟩, ⟨56, true, (161159/500000)⟩, ⟨48, true, (324469/1000000)⟩, ⟨378, true, (95461/1000000)⟩, ⟨367, true, (6897/62500)⟩, ⟨78, true, (96393/250000)⟩, ⟨67, true, (68159/500000)⟩, ⟨56, false, (552883/1000000)⟩, ⟨478, true, (34519/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 21, 22, 23, 24, 26, 29, 30, 34, 35, 36, 37, 43, 45, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [40, 54, 15, 18, 65, 14, 4], ⟨568, true, (57991/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [41, 55, 16, 19, 26, 24, 11], ⟨678, true, (72809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [10, 26, 28, 20, 24, 58, 30], ⟨468, true, (28167/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [30, 49, 29, 69, 25, 53, 0], ⟨478, true, (139981/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [31, 50, 30, 70, 69, 3], ⟨578, true, (31151/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [41, 4, 68, 26, 73, 22], ⟨36, true, (54799/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [42, 5, 69, 27, 42], ⟨56, false, (551531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [43, 6, 70, 28, 26, 12], ⟨16, true, (37069/250000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (37069/250000)⟩, ⟨56, false, (551531/1000000)⟩, ⟨36, true, (54799/500000)⟩, ⟨578, true, (31151/200000)⟩, ⟨478, true, (139981/1000000)⟩, ⟨468, true, (28167/200000)⟩, ⟨678, true, (72809/500000)⟩, ⟨568, true, (57991/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [44, 7, 71, 29, 49, 22], ⟨356, false, (85043/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 7, 72, 35, 79, 29, 71], ⟨236, true, (64093/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [44, 62, 70, 0, 43, 41], ⟨569, false, (624803/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 59, 60, 62, 20, 79, 18], ⟨37, true, (386219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 60, 61, 63, 79, 33, 4], ⟨67, true, (138983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 61, 62, 64, 35, 78, 18], ⟨78, true, (97733/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [44, 62, 63, 65, 26, 25, 68], ⟨367, true, (11063/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [45, 63, 64, 66, 71, 29, 31], ⟨378, true, (2421/25000)⟩⟩]
def state19 : List Endpoint := [⟨378, true, (2421/25000)⟩, ⟨367, true, (11063/100000)⟩, ⟨78, true, (97733/250000)⟩, ⟨67, true, (138983/1000000)⟩, ⟨37, true, (386219/1000000)⟩, ⟨569, false, (624803/1000000)⟩, ⟨236, true, (64093/500000)⟩, ⟨356, false, (85043/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [16, 18, 62, 64, 74, 73, 28], ⟨347, true, (160509/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 60, 61, 63, 36, 9, 81], ⟨17, true, (106437/1000000)⟩⟩, ⟨.polynomial 36, [12, 10, 72], ⟨13, true, (175437/500000)⟩⟩, ⟨.polynomial 37, [86, 82, 16], ⟨48, true, (65367/200000)⟩⟩, ⟨.polynomial 38, [86, 7, 66], ⟨56, true, (324983/1000000)⟩⟩, ⟨.polynomial 40, [13, 84, 34], ⟨18, true, (369671/1000000)⟩⟩, ⟨.polynomial 41, [12, 83, 7], ⟨237, true, (41477/125000)⟩⟩, ⟨.polynomial 42, [71, 69, 25], ⟨156, true, (145143/500000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (145143/500000)⟩, ⟨237, true, (41477/125000)⟩, ⟨18, true, (369671/1000000)⟩, ⟨56, true, (324983/1000000)⟩, ⟨48, true, (65367/200000)⟩, ⟨13, true, (175437/500000)⟩, ⟨17, true, (106437/1000000)⟩, ⟨347, true, (160509/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 43, [72, 19, 34], ⟨158, true, (50011/125000)⟩⟩, ⟨.polynomial 1, [93, 89, 6, 28, 64], ⟨15, true, (26099/200000)⟩⟩, ⟨.polynomial 2, [94, 89, 43, 5, 62], ⟨36, true, (21979/200000)⟩⟩, ⟨.polynomial 49, [1, 90, 6, 5, 63], ⟨16, true, (150911/1000000)⟩⟩, ⟨.polynomial 44, [83, 81, 42, 82, 19], ⟨138, true, (57107/500000)⟩⟩, ⟨.polynomial 7, [97, 75, 95, 40, 22], ⟨357, true, (36663/250000)⟩⟩, ⟨.polynomial 9, [96, 29, 95, 76, 23], ⟨578, true, (156137/1000000)⟩⟩, ⟨.polynomial 46, [11, 6, 9, 81, 67], ⟨148, true, (47103/250000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (47103/250000)⟩, ⟨578, true, (156137/1000000)⟩, ⟨357, true, (36663/250000)⟩, ⟨138, true, (57107/500000)⟩, ⟨16, true, (150911/1000000)⟩, ⟨36, true, (21979/200000)⟩, ⟨15, true, (26099/200000)⟩, ⟨158, true, (50011/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨148, true, (47103/250000)⟩, ⟨578, true, (156137/1000000)⟩, ⟨357, true, (36663/250000)⟩, ⟨138, true, (57107/500000)⟩, ⟨16, true, (150911/1000000)⟩, ⟨36, true, (21979/200000)⟩, ⟨15, true, (26099/200000)⟩, ⟨156, true, (145143/500000)⟩, ⟨237, true, (41477/125000)⟩, ⟨18, true, (369671/1000000)⟩, ⟨56, true, (324983/1000000)⟩, ⟨48, true, (65367/200000)⟩, ⟨17, true, (106437/1000000)⟩, ⟨347, true, (160509/1000000)⟩, ⟨378, true, (2421/25000)⟩, ⟨78, true, (97733/250000)⟩, ⟨67, true, (138983/1000000)⟩, ⟨37, true, (386219/1000000)⟩, ⟨56, false, (551531/1000000)⟩, ⟨478, true, (139981/1000000)⟩, ⟨45, true, (12937/40000)⟩, ⟨346, true, (597/5000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 25, 28, 38, 44, 46, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [52, 10, 49, 20, 21, 6, 36], ⟨146, true, (209457/1000000)⟩⟩, ⟨.polynomial 14, [53, 62, 45, 64, 14, 7, 34], ⟨137, true, (181099/1000000)⟩⟩, ⟨.polynomial 47, [51, 62, 50, 8, 5, 12, 38], ⟨168, true, (12983/100000)⟩⟩, ⟨.polynomial 15, [55, 61, 2, 26, 52, 14, 33], ⟨346, true, (29997/250000)⟩⟩, ⟨.polynomial 16, [54, 62, 11, 27, 53, 64, 34], ⟨356, true, (175833/1000000)⟩⟩, ⟨.polynomial 20, [11, 24, 14, 51, 65, 49, 29], ⟨47, true, (139621/1000000)⟩⟩, ⟨.polynomial 22, [51, 18, 66, 50, 17, 49, 39], ⟨178, true, (2374/15625)⟩⟩, ⟨.polynomial 24, [12, 69, 3], ⟨34, true, (322883/1000000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (322883/1000000)⟩, ⟨178, true, (2374/15625)⟩, ⟨47, true, (139621/1000000)⟩, ⟨356, true, (175833/1000000)⟩, ⟨346, true, (29997/250000)⟩, ⟨168, true, (12983/100000)⟩, ⟨137, true, (181099/1000000)⟩, ⟨146, true, (209457/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [13, 12, 57], ⟨13, true, (176903/500000)⟩⟩, ⟨.polynomial 27, [3, 70, 55], ⟨45, true, (325621/1000000)⟩⟩, ⟨.polynomial 31, [14, 68, 7], ⟨18, true, (373741/1000000)⟩⟩, ⟨.polynomial 33, [54, 12, 4], ⟨158, true, (401073/1000000)⟩⟩, ⟨.polynomial 34, [52, 30], ⟨59, true, (64291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 9, 75, 18, 25, 11, 57], ⟨167, true, (52341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [50, 16, 75, 31, 37, 45], ⟨78, false, (313233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 64, 19, 20, 26, 66, 15], ⟨468, true, (141837/1000000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (141837/1000000)⟩, ⟨78, false, (313233/500000)⟩, ⟨167, true, (52341/500000)⟩, ⟨59, true, (64291/500000)⟩, ⟨158, true, (401073/1000000)⟩, ⟨18, true, (373741/1000000)⟩, ⟨45, true, (325621/1000000)⟩, ⟨13, true, (176903/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [51, 65, 20, 21, 48, 43], ⟨156, false, (700041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 66, 21, 22, 77, 39, 5], ⟨568, true, (232303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 67, 22, 23, 33, 32, 11], ⟨678, true, (73727/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 60, 35, 80, 30, 64, 3], ⟨478, true, (17583/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [38, 61, 36, 81, 80, 2], ⟨578, true, (78097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [52, 3, 79, 31, 52], ⟨56, false, (68899/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [53, 4, 80, 32, 28, 11], ⟨16, true, (7621/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [54, 5, 81, 33, 59, 45], ⟨356, false, (422253/1000000)⟩⟩]
def state24 : List Endpoint := [⟨356, false, (422253/1000000)⟩, ⟨16, true, (7621/50000)⟩, ⟨56, false, (68899/125000)⟩, ⟨578, true, (78097/500000)⟩, ⟨478, true, (17583/125000)⟩, ⟨678, true, (73727/500000)⟩, ⟨568, true, (232303/1000000)⟩, ⟨156, false, (700041/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 5, 82, 40, 89, 32, 81], ⟨236, true, (32113/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [54, 72, 80, 0, 53, 51], ⟨569, false, (624537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 69, 70, 72, 18, 89, 17], ⟨37, true, (193921/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 70, 71, 73, 89, 37, 4], ⟨67, true, (140083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 71, 72, 74, 24, 23, 77], ⟨367, true, (13843/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 72, 73, 75, 13, 11, 26], ⟨678, true, (148327/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 16, 71, 73, 83, 82, 26], ⟨347, true, (160957/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 69, 70, 72, 37, 8, 90], ⟨17, true, (107431/1000000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (107431/1000000)⟩, ⟨347, true, (160957/1000000)⟩, ⟨678, true, (148327/1000000)⟩, ⟨367, true, (13843/125000)⟩, ⟨67, true, (140083/1000000)⟩, ⟨37, true, (193921/500000)⟩, ⟨569, false, (624537/1000000)⟩, ⟨236, true, (32113/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨17, true, (107431/1000000)⟩, ⟨347, true, (160957/1000000)⟩, ⟨678, true, (148327/1000000)⟩, ⟨367, true, (13843/125000)⟩, ⟨67, true, (140083/1000000)⟩, ⟨37, true, (193921/500000)⟩, ⟨236, true, (32113/250000)⟩, ⟨356, false, (422253/1000000)⟩, ⟨16, true, (7621/50000)⟩, ⟨56, false, (68899/125000)⟩, ⟨578, true, (78097/500000)⟩, ⟨478, true, (17583/125000)⟩, ⟨568, true, (232303/1000000)⟩, ⟨468, true, (141837/1000000)⟩, ⟨167, true, (52341/500000)⟩, ⟨59, true, (64291/500000)⟩, ⟨45, true, (325621/1000000)⟩, ⟨178, true, (2374/15625)⟩, ⟨356, true, (175833/1000000)⟩, ⟨346, true, (29997/250000)⟩, ⟨168, true, (12983/100000)⟩, ⟨36, true, (21979/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 22, 25, 27, 28, 29, 37, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [21, 8, 49], ⟨13, true, (71063/200000)⟩⟩, ⟨.polynomial 37, [63, 59, 14], ⟨48, true, (327837/1000000)⟩⟩, ⟨.polynomial 38, [63, 6, 43], ⟨56, true, (326083/1000000)⟩⟩, ⟨.polynomial 40, [11, 61, 23], ⟨18, true, (1501/4000)⟩⟩, ⟨.polynomial 41, [10, 60, 7], ⟨237, true, (83049/250000)⟩⟩, ⟨.polynomial 42, [48, 46, 19], ⟨156, true, (145341/500000)⟩⟩, ⟨.polynomial 43, [49, 16, 23], ⟨158, true, (40113/100000)⟩⟩, ⟨.polynomial 1, [70, 66, 6, 22, 41], ⟨15, true, (131329/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (131329/1000000)⟩, ⟨158, true, (40113/100000)⟩, ⟨156, true, (145341/500000)⟩, ⟨237, true, (83049/250000)⟩, ⟨18, true, (1501/4000)⟩, ⟨56, true, (326083/1000000)⟩, ⟨48, true, (327837/1000000)⟩, ⟨13, true, (71063/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 2, [71, 66, 31, 5, 39], ⟨36, true, (55009/500000)⟩⟩, ⟨.polynomial 49, [1, 67, 6, 5, 40], ⟨16, true, (153539/1000000)⟩⟩, ⟨.polynomial 44, [60, 58, 32, 59, 17], ⟨138, true, (23003/200000)⟩⟩, ⟨.polynomial 7, [74, 52, 72, 29, 20], ⟨357, true, (73381/500000)⟩⟩, ⟨.polynomial 9, [73, 24, 72, 53, 21], ⟨578, true, (15629/100000)⟩⟩, ⟨.polynomial 46, [11, 6, 9, 58, 44], ⟨148, true, (189851/1000000)⟩⟩, ⟨.polynomial 13, [66, 11, 63, 30, 33, 6, 50], ⟨146, true, (26303/125000)⟩⟩, ⟨.polynomial 14, [67, 76, 59, 78, 16, 7, 48], ⟨137, true, (90689/500000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (90689/500000)⟩, ⟨146, true, (26303/125000)⟩, ⟨148, true, (189851/1000000)⟩, ⟨578, true, (15629/100000)⟩, ⟨357, true, (73381/500000)⟩, ⟨138, true, (23003/200000)⟩, ⟨16, true, (153539/1000000)⟩, ⟨36, true, (55009/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [65, 76, 64, 8, 5, 13, 52], ⟨168, true, (3259/25000)⟩⟩, ⟨.polynomial 15, [69, 75, 2, 40, 66, 15, 47], ⟨346, true, (120237/1000000)⟩⟩, ⟨.polynomial 16, [68, 76, 12, 41, 67, 78, 48], ⟨356, true, (43971/250000)⟩⟩, ⟨.polynomial 20, [11, 30, 15, 65, 79, 63, 43], ⟨47, true, (28097/200000)⟩⟩, ⟨.polynomial 22, [65, 20, 80, 64, 18, 63, 53], ⟨178, true, (30441/200000)⟩⟩, ⟨.polynomial 24, [12, 83, 3], ⟨34, true, (64651/200000)⟩⟩, ⟨.polynomial 25, [13, 12, 71], ⟨13, true, (356557/1000000)⟩⟩, ⟨.polynomial 27, [3, 84, 69], ⟨45, true, (65297/200000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (65297/200000)⟩, ⟨13, true, (356557/1000000)⟩, ⟨34, true, (64651/200000)⟩, ⟨178, true, (30441/200000)⟩, ⟨47, true, (28097/200000)⟩, ⟨356, true, (43971/250000)⟩, ⟨346, true, (120237/1000000)⟩, ⟨168, true, (3259/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 31, [14, 82, 7], ⟨18, true, (376899/1000000)⟩⟩, ⟨.polynomial 33, [68, 12, 4], ⟨158, true, (80299/200000)⟩⟩, ⟨.polynomial 34, [66, 35], ⟨59, true, (64337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [64, 9, 89, 18, 27, 11, 71], ⟨167, true, (104859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 16, 89, 33, 51, 59], ⟨78, false, (156589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 78, 19, 20, 27, 80, 15], ⟨468, true, (28447/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [65, 79, 20, 21, 62, 57], ⟨156, false, (349939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 80, 21, 22, 91, 53, 5], ⟨568, true, (23243/100000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (23243/100000)⟩, ⟨156, false, (349939/500000)⟩, ⟨468, true, (28447/200000)⟩, ⟨78, false, (156589/250000)⟩, ⟨167, true, (104859/1000000)⟩, ⟨59, true, (64337/500000)⟩, ⟨158, true, (80299/200000)⟩, ⟨18, true, (376899/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨568, true, (23243/100000)⟩, ⟨156, false, (349939/500000)⟩, ⟨468, true, (28447/200000)⟩, ⟨78, false, (156589/250000)⟩, ⟨167, true, (104859/1000000)⟩, ⟨59, true, (64337/500000)⟩, ⟨18, true, (376899/1000000)⟩, ⟨45, true, (65297/200000)⟩, ⟨13, true, (356557/1000000)⟩, ⟨34, true, (64651/200000)⟩, ⟨178, true, (30441/200000)⟩, ⟨356, true, (43971/250000)⟩, ⟨346, true, (120237/1000000)⟩, ⟨168, true, (3259/25000)⟩, ⟨36, true, (55009/500000)⟩, ⟨15, true, (131329/1000000)⟩, ⟨237, true, (83049/250000)⟩, ⟨56, true, (326083/1000000)⟩, ⟨48, true, (327837/1000000)⟩, ⟨678, true, (148327/1000000)⟩, ⟨67, true, (140083/1000000)⟩, ⟨56, false, (68899/125000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 23, 24, 27, 29, 30, 34, 36, 41, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [21, 41, 20, 61, 18, 45, 2], ⟨478, true, (14093/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [22, 42, 21, 62, 61, 1], ⟨578, true, (19539/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [33, 2, 60, 19, 33], ⟨56, false, (110213/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [34, 3, 61, 20, 18, 9], ⟨16, true, (19269/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [35, 4, 62, 21, 40, 26], ⟨356, false, (42103/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 24, 63, 25, 70, 21, 62], ⟨236, true, (25703/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [35, 53, 61, 0, 34, 32], ⟨569, false, (312237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 50, 51, 53, 16, 70, 15], ⟨37, true, (388539/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (388539/1000000)⟩, ⟨569, false, (312237/500000)⟩, ⟨236, true, (25703/200000)⟩, ⟨356, false, (42103/100000)⟩, ⟨16, true, (19269/125000)⟩, ⟨56, false, (110213/200000)⟩, ⟨578, true, (19539/125000)⟩, ⟨478, true, (14093/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 51, 52, 54, 70, 25, 4], ⟨67, true, (140541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 52, 53, 55, 21, 20, 58], ⟨367, true, (13849/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [35, 53, 54, 56, 12, 10, 23], ⟨678, true, (14877/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [12, 15, 52, 54, 64, 63, 23], ⟨347, true, (80573/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 50, 51, 53, 27, 8, 71], ⟨17, true, (21563/200000)⟩⟩, ⟨.polynomial 36, [27, 9, 62], ⟨13, true, (35717/100000)⟩⟩, ⟨.polynomial 37, [76, 72, 16], ⟨48, true, (65647/200000)⟩⟩, ⟨.polynomial 38, [76, 6, 56], ⟨56, true, (326541/1000000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (326541/1000000)⟩, ⟨48, true, (65647/200000)⟩, ⟨13, true, (35717/100000)⟩, ⟨17, true, (21563/200000)⟩, ⟨347, true, (80573/500000)⟩, ⟨678, true, (14877/100000)⟩, ⟨367, true, (13849/125000)⟩, ⟨67, true, (140541/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [12, 74, 29], ⟨18, true, (47189/125000)⟩⟩, ⟨.polynomial 41, [11, 73, 7], ⟨237, true, (332307/1000000)⟩⟩, ⟨.polynomial 42, [61, 59, 22], ⟨156, true, (290859/1000000)⟩⟩, ⟨.polynomial 43, [62, 17, 29], ⟨158, true, (401517/1000000)⟩⟩, ⟨.polynomial 1, [83, 79, 6, 25, 54], ⟨15, true, (131653/1000000)⟩⟩, ⟨.polynomial 2, [84, 79, 44, 5, 52], ⟨36, true, (110069/1000000)⟩⟩, ⟨.polynomial 49, [1, 80, 6, 5, 53], ⟨16, true, (38653/250000)⟩⟩, ⟨.polynomial 44, [73, 71, 45, 72, 18], ⟨138, true, (115349/1000000)⟩⟩]
def state32 : List Endpoint := [⟨138, true, (115349/1000000)⟩, ⟨16, true, (38653/250000)⟩, ⟨36, true, (110069/1000000)⟩, ⟨15, true, (131653/1000000)⟩, ⟨158, true, (401517/1000000)⟩, ⟨156, true, (290859/1000000)⟩, ⟨237, true, (332307/1000000)⟩, ⟨18, true, (47189/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 7, [87, 65, 85, 35, 21], ⟨357, true, (29361/200000)⟩⟩, ⟨.polynomial 9, [86, 25, 85, 66, 22], ⟨578, true, (39087/250000)⟩⟩, ⟨.polynomial 46, [11, 6, 9, 71, 57], ⟨148, true, (95209/500000)⟩⟩, ⟨.polynomial 13, [79, 11, 76, 34, 39, 6, 63], ⟨146, true, (10541/50000)⟩⟩, ⟨.polynomial 14, [80, 89, 72, 91, 16, 7, 61], ⟨137, true, (18149/100000)⟩⟩, ⟨.polynomial 47, [78, 89, 77, 8, 5, 13, 65], ⟨168, true, (130579/1000000)⟩⟩, ⟨.polynomial 15, [82, 88, 2, 53, 79, 15, 60], ⟨346, true, (60169/500000)⟩⟩, ⟨.polynomial 16, [81, 89, 12, 54, 80, 91, 61], ⟨356, true, (175907/1000000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (175907/1000000)⟩, ⟨346, true, (60169/500000)⟩, ⟨168, true, (130579/1000000)⟩, ⟨137, true, (18149/100000)⟩, ⟨146, true, (10541/50000)⟩, ⟨148, true, (95209/500000)⟩, ⟨578, true, (39087/250000)⟩, ⟨357, true, (29361/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨356, true, (175907/1000000)⟩, ⟨346, true, (60169/500000)⟩, ⟨168, true, (130579/1000000)⟩, ⟨137, true, (18149/100000)⟩, ⟨148, true, (95209/500000)⟩, ⟨578, true, (39087/250000)⟩, ⟨357, true, (29361/200000)⟩, ⟨16, true, (38653/250000)⟩, ⟨36, true, (110069/1000000)⟩, ⟨15, true, (131653/1000000)⟩, ⟨237, true, (332307/1000000)⟩, ⟨18, true, (47189/125000)⟩, ⟨56, true, (326541/1000000)⟩, ⟨48, true, (65647/200000)⟩, ⟨17, true, (21563/200000)⟩, ⟨678, true, (14877/100000)⟩, ⟨67, true, (140541/1000000)⟩, ⟨37, true, (388539/1000000)⟩, ⟨56, false, (110213/200000)⟩, ⟨478, true, (14093/100000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 19, 21, 23, 24, 29, 31, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 20, [9, 19, 11, 44, 58, 42, 22], ⟨47, true, (4401/31250)⟩⟩, ⟨.polynomial 22, [44, 15, 59, 43, 14, 42, 32], ⟨178, true, (152311/1000000)⟩⟩, ⟨.polynomial 24, [10, 62, 3], ⟨34, true, (323407/1000000)⟩⟩, ⟨.polynomial 25, [11, 10, 50], ⟨13, true, (357681/1000000)⟩⟩, ⟨.polynomial 27, [3, 63, 48], ⟨45, true, (20427/62500)⟩⟩, ⟨.polynomial 31, [12, 61, 7], ⟨18, true, (378191/1000000)⟩⟩, ⟨.polynomial 33, [47, 11, 4], ⟨158, true, (401659/1000000)⟩⟩, ⟨.polynomial 34, [45, 25], ⟨59, true, (128709/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (128709/1000000)⟩, ⟨158, true, (401659/1000000)⟩, ⟨18, true, (378191/1000000)⟩, ⟨45, true, (20427/62500)⟩, ⟨13, true, (357681/1000000)⟩, ⟨34, true, (323407/1000000)⟩, ⟨178, true, (152311/1000000)⟩, ⟨47, true, (4401/31250)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [43, 9, 68, 16, 22, 11, 50], ⟨167, true, (104929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [43, 15, 68, 26, 30, 38], ⟨78, false, (626313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [43, 57, 17, 18, 23, 59, 14], ⟨468, true, (71197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [44, 58, 18, 19, 41, 36], ⟨156, false, (69981/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [45, 59, 19, 20, 70, 32, 5], ⟨568, true, (232481/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 52, 29, 72, 26, 56, 2], ⟨478, true, (28207/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [32, 53, 30, 73, 72, 1], ⟨578, true, (39089/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [44, 2, 71, 27, 44], ⟨56, false, (275507/500000)⟩⟩]
def state35 : List Endpoint := [⟨56, false, (275507/500000)⟩, ⟨578, true, (39089/250000)⟩, ⟨478, true, (28207/200000)⟩, ⟨568, true, (232481/1000000)⟩, ⟨156, false, (69981/100000)⟩, ⟨468, true, (71197/500000)⟩, ⟨78, false, (626313/1000000)⟩, ⟨167, true, (104929/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [45, 3, 72, 28, 25, 10], ⟨16, true, (30973/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [46, 4, 73, 29, 51, 37], ⟨356, false, (420521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 33, 74, 34, 81, 28, 73], ⟨236, true, (64267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [46, 64, 72, 0, 45, 43], ⟨569, false, (124891/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 61, 62, 64, 17, 81, 16], ⟨37, true, (388823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 62, 63, 65, 81, 33, 4], ⟨67, true, (14073/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 63, 64, 66, 23, 22, 69], ⟨367, true, (27703/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [46, 64, 65, 67, 12, 10, 25], ⟨678, true, (18619/125000)⟩⟩]
def state36 : List Endpoint := [⟨678, true, (18619/125000)⟩, ⟨367, true, (27703/250000)⟩, ⟨67, true, (14073/100000)⟩, ⟨37, true, (388823/1000000)⟩, ⟨569, false, (124891/200000)⟩, ⟨236, true, (64267/500000)⟩, ⟨356, false, (420521/1000000)⟩, ⟨16, true, (30973/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [12, 15, 63, 65, 75, 74, 25], ⟨347, true, (161223/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 61, 62, 64, 34, 8, 82], ⟨17, true, (10797/100000)⟩⟩, ⟨.polynomial 36, [34, 9, 73], ⟨13, true, (178967/500000)⟩⟩, ⟨.polynomial 37, [87, 83, 16], ⟨48, true, (164197/500000)⟩⟩, ⟨.polynomial 38, [87, 6, 67], ⟨56, true, (32673/100000)⟩⟩, ⟨.polynomial 40, [12, 85, 31], ⟨18, true, (94611/250000)⟩⟩, ⟨.polynomial 41, [11, 84, 7], ⟨237, true, (166173/500000)⟩⟩, ⟨.polynomial 42, [72, 70, 22], ⟨156, true, (290929/1000000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (290929/1000000)⟩, ⟨237, true, (166173/500000)⟩, ⟨18, true, (94611/250000)⟩, ⟨56, true, (32673/100000)⟩, ⟨48, true, (164197/500000)⟩, ⟨13, true, (178967/500000)⟩, ⟨17, true, (10797/100000)⟩, ⟨347, true, (161223/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [73, 17, 30], ⟨158, true, (401667/1000000)⟩⟩, ⟨.polynomial 1, [94, 90, 6, 25, 65], ⟨15, true, (26357/200000)⟩⟩, ⟨.polynomial 2, [95, 90, 55, 5, 63], ⟨36, true, (11009/100000)⟩⟩, ⟨.polynomial 49, [1, 91, 6, 5, 64], ⟨16, true, (31011/200000)⟩⟩, ⟨.polynomial 44, [84, 82, 56, 83, 18], ⟨138, true, (3609/31250)⟩⟩, ⟨.polynomial 7, [98, 76, 96, 37, 21], ⟨357, true, (73411/500000)⟩⟩, ⟨.polynomial 9, [97, 25, 96, 77, 22], ⟨578, true, (156371/1000000)⟩⟩, ⟨.polynomial 46, [11, 6, 9, 82, 68], ⟨148, true, (95323/500000)⟩⟩]
def state38 : List Endpoint := [⟨148, true, (95323/500000)⟩, ⟨578, true, (156371/1000000)⟩, ⟨357, true, (73411/500000)⟩, ⟨138, true, (3609/31250)⟩, ⟨16, true, (31011/200000)⟩, ⟨36, true, (11009/100000)⟩, ⟨15, true, (26357/200000)⟩, ⟨158, true, (401667/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨148, true, (95323/500000)⟩, ⟨578, true, (156371/1000000)⟩, ⟨357, true, (73411/500000)⟩, ⟨138, true, (3609/31250)⟩, ⟨16, true, (31011/200000)⟩, ⟨36, true, (11009/100000)⟩, ⟨15, true, (26357/200000)⟩, ⟨156, true, (290929/1000000)⟩, ⟨237, true, (166173/500000)⟩, ⟨18, true, (94611/250000)⟩, ⟨56, true, (32673/100000)⟩, ⟨48, true, (164197/500000)⟩, ⟨17, true, (10797/100000)⟩, ⟨347, true, (161223/1000000)⟩, ⟨678, true, (18619/125000)⟩, ⟨67, true, (14073/100000)⟩, ⟨37, true, (388823/1000000)⟩, ⟨56, false, (275507/500000)⟩, ⟨478, true, (28207/200000)⟩, ⟨45, true, (20427/62500)⟩, ⟨346, true, (60169/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 24, 26, 35, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 13, [51, 10, 48, 19, 20, 6, 35], ⟨146, true, (210981/1000000)⟩⟩, ⟨.polynomial 14, [52, 61, 44, 63, 14, 7, 33], ⟨137, true, (36307/200000)⟩⟩, ⟨.polynomial 47, [50, 61, 49, 8, 5, 12, 37], ⟨168, true, (130669/1000000)⟩⟩, ⟨.polynomial 15, [54, 60, 2, 25, 51, 14, 32], ⟨346, true, (60189/500000)⟩⟩, ⟨.polynomial 16, [53, 61, 11, 26, 52, 63, 33], ⟨356, true, (175917/1000000)⟩⟩, ⟨.polynomial 20, [11, 23, 14, 50, 64, 48, 28], ⟨47, true, (140973/1000000)⟩⟩, ⟨.polynomial 22, [50, 18, 65, 49, 17, 48, 38], ⟨178, true, (152353/1000000)⟩⟩, ⟨.polynomial 24, [12, 68, 3], ⟨34, true, (80867/250000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (80867/250000)⟩, ⟨178, true, (152353/1000000)⟩, ⟨47, true, (140973/1000000)⟩, ⟨356, true, (175917/1000000)⟩, ⟨346, true, (60189/500000)⟩, ⟨168, true, (130669/1000000)⟩, ⟨137, true, (36307/200000)⟩, ⟨146, true, (210981/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [13, 12, 56], ⟨13, true, (71629/200000)⟩⟩, ⟨.polynomial 27, [3, 69, 54], ⟨45, true, (326973/1000000)⟩⟩, ⟨.polynomial 31, [14, 67, 7], ⟨18, true, (94681/250000)⟩⟩, ⟨.polynomial 33, [53, 12, 4], ⟨158, true, (100431/250000)⟩⟩, ⟨.polynomial 34, [51, 29], ⟨59, true, (128723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 9, 74, 18, 25, 11, 56], ⟨167, true, (26239/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 16, 74, 30, 36, 44], ⟨78, false, (78287/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 63, 19, 20, 26, 65, 15], ⟨468, true, (142457/1000000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (142457/1000000)⟩, ⟨78, false, (78287/125000)⟩, ⟨167, true, (26239/250000)⟩, ⟨59, true, (128723/1000000)⟩, ⟨158, true, (100431/250000)⟩, ⟨18, true, (94681/250000)⟩, ⟨45, true, (326973/1000000)⟩, ⟨13, true, (71629/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [50, 64, 20, 21, 47, 42], ⟨156, false, (349891/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [51, 65, 21, 22, 76, 38, 5], ⟨568, true, (116251/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [35, 58, 33, 78, 29, 62, 2], ⟨478, true, (141077/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [36, 59, 34, 79, 78, 1], ⟨578, true, (78187/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [50, 2, 77, 30, 50], ⟨56, false, (550993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [51, 3, 78, 31, 27, 10], ⟨16, true, (155159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [52, 4, 79, 32, 57, 43], ⟨356, false, (420311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 37, 80, 38, 87, 31, 79], ⟨236, true, (6427/50000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (6427/50000)⟩, ⟨356, false, (420311/1000000)⟩, ⟨16, true, (155159/1000000)⟩, ⟨56, false, (550993/1000000)⟩, ⟨578, true, (78187/500000)⟩, ⟨478, true, (141077/1000000)⟩, ⟨568, true, (116251/500000)⟩, ⟨156, false, (349891/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [52, 70, 78, 0, 51, 49], ⟨569, false, (624449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 67, 68, 70, 17, 87, 16], ⟨37, true, (388939/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 68, 69, 71, 87, 36, 4], ⟨67, true, (17601/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 69, 70, 72, 23, 22, 75], ⟨367, true, (5541/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 70, 71, 73, 12, 10, 25], ⟨678, true, (149027/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [12, 15, 69, 71, 81, 80, 25], ⟨347, true, (161253/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 67, 68, 70, 36, 8, 88], ⟨17, true, (108033/1000000)⟩⟩, ⟨.polynomial 36, [36, 9, 79], ⟨13, true, (358249/1000000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (358249/1000000)⟩, ⟨17, true, (108033/1000000)⟩, ⟨347, true, (161253/1000000)⟩, ⟨678, true, (149027/1000000)⟩, ⟨367, true, (5541/50000)⟩, ⟨67, true, (17601/125000)⟩, ⟨37, true, (388939/1000000)⟩, ⟨569, false, (624449/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [93, 89, 16], ⟨48, true, (328457/1000000)⟩⟩, ⟨.polynomial 38, [93, 6, 73], ⟨56, true, (40851/125000)⟩⟩, ⟨.polynomial 40, [12, 91, 31], ⟨18, true, (94707/250000)⟩⟩, ⟨.polynomial 41, [11, 90, 7], ⟨237, true, (8309/25000)⟩⟩, ⟨.polynomial 42, [78, 76, 22], ⟨156, true, (72739/250000)⟩⟩, ⟨.polynomial 43, [79, 17, 30], ⟨158, true, (401727/1000000)⟩⟩, ⟨.polynomial 1, [100, 96, 6, 25, 71], ⟨15, true, (131839/1000000)⟩⟩, ⟨.polynomial 2, [101, 96, 61, 5, 69], ⟨36, true, (110099/1000000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (110099/1000000)⟩, ⟨15, true, (131839/1000000)⟩, ⟨158, true, (401727/1000000)⟩, ⟨156, true, (72739/250000)⟩, ⟨237, true, (8309/25000)⟩, ⟨18, true, (94707/250000)⟩, ⟨56, true, (40851/125000)⟩, ⟨48, true, (328457/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨36, true, (110099/1000000)⟩, ⟨15, true, (131839/1000000)⟩, ⟨158, true, (401727/1000000)⟩, ⟨156, true, (72739/250000)⟩, ⟨237, true, (8309/25000)⟩, ⟨18, true, (94707/250000)⟩, ⟨56, true, (40851/125000)⟩, ⟨48, true, (328457/1000000)⟩, ⟨17, true, (108033/1000000)⟩, ⟨347, true, (161253/1000000)⟩, ⟨678, true, (149027/1000000)⟩, ⟨67, true, (17601/125000)⟩, ⟨37, true, (388939/1000000)⟩, ⟨356, false, (420311/1000000)⟩, ⟨56, false, (550993/1000000)⟩, ⟨478, true, (141077/1000000)⟩, ⟨568, true, (116251/500000)⟩, ⟨45, true, (326973/1000000)⟩, ⟨356, true, (175917/1000000)⟩, ⟨346, true, (60189/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 19, 21, 22, 30, 35, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 49, [1, 56, 6, 5, 29], ⟨16, true, (155237/1000000)⟩⟩, ⟨.polynomial 44, [49, 47, 21, 48, 14], ⟨138, true, (57773/500000)⟩⟩, ⟨.polynomial 7, [63, 41, 61, 20, 16], ⟨357, true, (146829/1000000)⟩⟩, ⟨.polynomial 9, [62, 19, 61, 42, 17], ⟨578, true, (7819/50000)⟩⟩, ⟨.polynomial 46, [11, 6, 9, 47, 33], ⟨148, true, (95369/500000)⟩⟩, ⟨.polynomial 13, [55, 11, 52, 22, 24, 6, 39], ⟨146, true, (211047/1000000)⟩⟩, ⟨.polynomial 14, [56, 65, 48, 67, 15, 7, 37], ⟨137, true, (90777/500000)⟩⟩, ⟨.polynomial 47, [54, 65, 53, 8, 5, 13, 41], ⟨168, true, (130707/1000000)⟩⟩]
def state44 : List Endpoint := [⟨168, true, (130707/1000000)⟩, ⟨137, true, (90777/500000)⟩, ⟨146, true, (211047/1000000)⟩, ⟨148, true, (95369/500000)⟩, ⟨578, true, (7819/50000)⟩, ⟨357, true, (146829/1000000)⟩, ⟨138, true, (57773/500000)⟩, ⟨16, true, (155237/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 15, [58, 64, 2, 29, 55, 15, 36], ⟨346, true, (24079/200000)⟩⟩, ⟨.polynomial 16, [57, 65, 12, 30, 56, 67, 37], ⟨356, true, (2199/12500)⟩⟩, ⟨.polynomial 20, [11, 25, 15, 54, 68, 52, 32], ⟨47, true, (17629/125000)⟩⟩, ⟨.polynomial 22, [54, 19, 69, 53, 18, 52, 42], ⟨178, true, (15237/100000)⟩⟩, ⟨.polynomial 24, [12, 72, 3], ⟨34, true, (161747/500000)⟩⟩, ⟨.polynomial 25, [13, 12, 60], ⟨13, true, (5599/15625)⟩⟩, ⟨.polynomial 27, [3, 73, 58], ⟨45, true, (40879/125000)⟩⟩, ⟨.polynomial 31, [14, 71, 7], ⟨18, true, (5921/15625)⟩⟩]
def state45 : List Endpoint := [⟨18, true, (5921/15625)⟩, ⟨45, true, (40879/125000)⟩, ⟨13, true, (5599/15625)⟩, ⟨34, true, (161747/500000)⟩, ⟨178, true, (15237/100000)⟩, ⟨47, true, (17629/125000)⟩, ⟨356, true, (2199/12500)⟩, ⟨346, true, (24079/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [57, 12, 4], ⟨158, true, (1607/4000)⟩⟩, ⟨.polynomial 34, [55, 31], ⟨59, true, (128729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [53, 9, 78, 18, 26, 11, 60], ⟨167, true, (13121/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [53, 16, 78, 31, 40, 48], ⟨78, false, (626289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 67, 19, 20, 27, 69, 15], ⟨468, true, (142483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [54, 68, 20, 21, 51, 46], ⟨156, false, (69977/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [55, 69, 21, 22, 80, 42, 5], ⟨568, true, (23251/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [37, 62, 34, 82, 81, 0], ⟨578, true, (78191/500000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (78191/500000)⟩, ⟨568, true, (23251/100000)⟩, ⟨156, false, (69977/100000)⟩, ⟨468, true, (142483/1000000)⟩, ⟨78, false, (626289/1000000)⟩, ⟨167, true, (13121/125000)⟩, ⟨59, true, (128729/1000000)⟩, ⟨158, true, (1607/4000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [53, 1, 80, 30, 53], ⟨56, false, (110197/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [54, 2, 81, 31, 26, 9], ⟨16, true, (155281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [55, 3, 82, 32, 60, 46], ⟨356, false, (6566/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 37, 83, 38, 90, 31, 82], ⟨236, true, (128543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [55, 73, 81, 0, 54, 52], ⟨569, false, (312223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 70, 71, 73, 16, 90, 15], ⟨37, true, (97247/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 71, 72, 74, 90, 36, 4], ⟨67, true, (3521/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [54, 72, 73, 75, 22, 21, 78], ⟨367, true, (13853/125000)⟩⟩]
def state47 : List Endpoint := [⟨367, true, (13853/125000)⟩, ⟨67, true, (3521/25000)⟩, ⟨37, true, (97247/250000)⟩, ⟨569, false, (312223/500000)⟩, ⟨236, true, (128543/1000000)⟩, ⟨356, false, (6566/15625)⟩, ⟨16, true, (155281/1000000)⟩, ⟨56, false, (110197/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨367, true, (13853/125000)⟩, ⟨67, true, (3521/25000)⟩, ⟨37, true, (97247/250000)⟩, ⟨569, false, (312223/500000)⟩, ⟨236, true, (128543/1000000)⟩, ⟨356, false, (6566/15625)⟩, ⟨16, true, (155281/1000000)⟩, ⟨56, false, (110197/200000)⟩, ⟨578, true, (78191/500000)⟩, ⟨568, true, (23251/100000)⟩, ⟨156, false, (69977/100000)⟩, ⟨468, true, (142483/1000000)⟩, ⟨167, true, (13121/125000)⟩, ⟨59, true, (128729/1000000)⟩, ⟨45, true, (40879/125000)⟩, ⟨178, true, (15237/100000)⟩, ⟨356, true, (2199/12500)⟩, ⟨346, true, (24079/200000)⟩, ⟨168, true, (130707/1000000)⟩, ⟨36, true, (110099/1000000)⟩, ⟨15, true, (131839/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 20, 22, 23, 24, 32, 33, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [23, 41, 42, 44, 11, 9, 18], ⟨678, true, (74529/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 13, 40, 42, 52, 51, 18], ⟨347, true, (80633/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 38, 39, 41, 22, 8, 59], ⟨17, true, (5403/50000)⟩⟩, ⟨.polynomial 36, [22, 9, 50], ⟨13, true, (17919/50000)⟩⟩, ⟨.polynomial 37, [64, 60, 15], ⟨48, true, (328483/1000000)⟩⟩, ⟨.polynomial 38, [64, 6, 44], ⟨56, true, (8171/25000)⟩⟩, ⟨.polynomial 40, [12, 62, 24], ⟨18, true, (94747/250000)⟩⟩, ⟨.polynomial 41, [11, 61, 7], ⟨237, true, (332367/1000000)⟩⟩]
def state48 : List Endpoint := [⟨237, true, (332367/1000000)⟩, ⟨18, true, (94747/250000)⟩, ⟨56, true, (8171/25000)⟩, ⟨48, true, (328483/1000000)⟩, ⟨13, true, (17919/50000)⟩, ⟨17, true, (5403/50000)⟩, ⟨347, true, (80633/500000)⟩, ⟨678, true, (74529/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [49, 47, 20], ⟨156, true, (36371/125000)⟩⟩, ⟨.polynomial 43, [50, 17, 24], ⟨158, true, (50219/125000)⟩⟩, ⟨.polynomial 1, [71, 67, 6, 23, 42], ⟨15, true, (65931/500000)⟩⟩, ⟨.polynomial 2, [72, 67, 33, 5, 40], ⟨36, true, (55051/500000)⟩⟩, ⟨.polynomial 49, [1, 68, 6, 5, 41], ⟨16, true, (155313/1000000)⟩⟩, ⟨.polynomial 44, [61, 59, 34, 60, 18], ⟨138, true, (11557/100000)⟩⟩, ⟨.polynomial 7, [75, 53, 73, 30, 21], ⟨357, true, (9177/62500)⟩⟩, ⟨.polynomial 9, [74, 24, 73, 54, 22], ⟨578, true, (4887/31250)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (4887/31250)⟩, ⟨357, true, (9177/62500)⟩, ⟨138, true, (11557/100000)⟩, ⟨16, true, (155313/1000000)⟩, ⟨36, true, (55051/500000)⟩, ⟨15, true, (65931/500000)⟩, ⟨158, true, (50219/125000)⟩, ⟨156, true, (36371/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [12, 56, 73, 64, 46], ⟨139, true, (22061/200000)⟩⟩, ⟨.polynomial 46, [12, 7, 10, 60, 46], ⟨148, true, (23847/125000)⟩⟩, ⟨.polynomial 13, [68, 12, 65, 32, 35, 7, 52], ⟨146, true, (8443/40000)⟩⟩, ⟨.polynomial 14, [69, 78, 61, 80, 17, 8, 50], ⟨137, true, (181561/1000000)⟩⟩, ⟨.polynomial 47, [67, 78, 66, 9, 6, 14, 54], ⟨168, true, (130723/1000000)⟩⟩, ⟨.polynomial 15, [71, 77, 2, 43, 68, 16, 49], ⟨346, true, (120401/1000000)⟩⟩, ⟨.polynomial 16, [70, 78, 13, 44, 69, 80, 50], ⟨356, true, (87961/500000)⟩⟩, ⟨.polynomial 22, [66, 20, 81, 65, 18, 64, 54], ⟨178, true, (152377/1000000)⟩⟩]
def state50 : List Endpoint := [⟨178, true, (152377/1000000)⟩, ⟨356, true, (87961/500000)⟩, ⟨346, true, (120401/1000000)⟩, ⟨168, true, (130723/1000000)⟩, ⟨137, true, (181561/1000000)⟩, ⟨146, true, (8443/40000)⟩, ⟨148, true, (23847/125000)⟩, ⟨139, true, (22061/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 24, [12, 84, 2], ⟨34, true, (323503/1000000)⟩⟩, ⟨.polynomial 48, [59, 84, 10], ⟨37, false, (636663/1000000)⟩⟩, ⟨.polynomial 25, [14, 13, 73], ⟨13, true, (71683/200000)⟩⟩, ⟨.polynomial 31, [14, 83, 6], ⟨18, true, (94759/250000)⟩⟩, ⟨.polynomial 33, [69, 12, 4], ⟨158, true, (401761/1000000)⟩⟩, ⟨.polynomial 34, [67, 36], ⟨59, true, (128731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [65, 8, 90, 18, 27, 10, 72], ⟨167, true, (104973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 16, 90, 33, 53, 60], ⟨78, false, (313143/500000)⟩⟩]
def state51 : List Endpoint := [⟨78, false, (313143/500000)⟩, ⟨167, true, (104973/1000000)⟩, ⟨59, true, (128731/1000000)⟩, ⟨158, true, (401761/1000000)⟩, ⟨18, true, (94759/250000)⟩, ⟨13, true, (71683/200000)⟩, ⟨37, false, (636663/1000000)⟩, ⟨34, true, (323503/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 17, 91, 34, 89, 15, 72], ⟨179, true, (23709/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 80, 20, 21, 28, 82, 15], ⟨468, true, (142493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [67, 81, 21, 22, 64, 59], ⟨156, false, (349883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 82, 22, 23, 93, 56, 6], ⟨568, true, (232513/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [43, 75, 37, 95, 9, 61, 83], ⟨137, false, (15763/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 1, 93, 31, 66], ⟨56, false, (275491/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [67, 2, 94, 32, 27, 10], ⟨16, true, (155331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [68, 3, 95, 33, 73, 60], ⟨356, false, (105047/250000)⟩⟩]
def state52 : List Endpoint := [⟨356, false, (105047/250000)⟩, ⟨16, true, (155331/1000000)⟩, ⟨56, false, (275491/500000)⟩, ⟨137, false, (15763/31250)⟩, ⟨568, true, (232513/1000000)⟩, ⟨156, false, (349883/500000)⟩, ⟨468, true, (142493/1000000)⟩, ⟨179, true, (23709/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨356, false, (105047/250000)⟩, ⟨16, true, (155331/1000000)⟩, ⟨56, false, (275491/500000)⟩, ⟨137, false, (15763/31250)⟩, ⟨568, true, (232513/1000000)⟩, ⟨156, false, (349883/500000)⟩, ⟨468, true, (142493/1000000)⟩, ⟨179, true, (23709/250000)⟩, ⟨78, false, (313143/500000)⟩, ⟨167, true, (104973/1000000)⟩, ⟨59, true, (128731/1000000)⟩, ⟨13, true, (71683/200000)⟩, ⟨37, false, (636663/1000000)⟩, ⟨34, true, (323503/1000000)⟩, ⟨356, true, (87961/500000)⟩, ⟨346, true, (120401/1000000)⟩, ⟨168, true, (130723/1000000)⟩, ⟨36, true, (55051/500000)⟩, ⟨15, true, (65931/500000)⟩, ⟨237, true, (332367/1000000)⟩, ⟨56, true, (8171/25000)⟩, ⟨678, true, (74529/500000)⟩, ⟨67, true, (3521/25000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 28, 29, 32, 34, 39, 41, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 21, 54, 22, 61, 19, 53], ⟨236, true, (4017/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [29, 45, 52, 0, 28, 27], ⟨569, false, (124889/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 42, 43, 45, 15, 61, 13], ⟨37, true, (389007/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 43, 44, 46, 61, 23, 4], ⟨67, true, (70427/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [29, 44, 45, 47, 19, 18, 50], ⟨367, true, (4433/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [30, 45, 46, 48, 11, 9, 21], ⟨678, true, (149071/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 15, 44, 46, 55, 54, 21], ⟨347, true, (161271/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 42, 43, 45, 25, 8, 62], ⟨17, true, (10807/100000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (10807/100000)⟩, ⟨347, true, (161271/1000000)⟩, ⟨678, true, (149071/1000000)⟩, ⟨367, true, (4433/40000)⟩, ⟨67, true, (70427/500000)⟩, ⟨37, true, (389007/1000000)⟩, ⟨569, false, (124889/200000)⟩, ⟨236, true, (4017/31250)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 36, [25, 9, 54], ⟨13, true, (358433/1000000)⟩⟩, ⟨.polynomial 37, [67, 63, 15], ⟨48, true, (328493/1000000)⟩⟩, ⟨.polynomial 38, [67, 6, 48], ⟨56, true, (163427/500000)⟩⟩, ⟨.polynomial 40, [12, 65, 27], ⟨18, true, (189527/500000)⟩⟩, ⟨.polynomial 41, [11, 64, 7], ⟨237, true, (332369/1000000)⟩⟩, ⟨.polynomial 51, [12, 64, 57], ⟨239, true, (19659/62500)⟩⟩, ⟨.polynomial 1, [73, 69, 5, 24, 46], ⟨15, true, (131871/1000000)⟩⟩, ⟨.polynomial 2, [74, 69, 39, 4, 44], ⟨36, true, (13763/125000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (13763/125000)⟩, ⟨15, true, (131871/1000000)⟩, ⟨239, true, (19659/62500)⟩, ⟨237, true, (332369/1000000)⟩, ⟨18, true, (189527/500000)⟩, ⟨56, true, (163427/500000)⟩, ⟨48, true, (328493/1000000)⟩, ⟨13, true, (358433/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [1, 70, 5, 4, 45], ⟨16, true, (31069/200000)⟩⟩, ⟨.polynomial 44, [64, 62, 40, 63, 17], ⟨138, true, (5779/50000)⟩⟩, ⟨.polynomial 7, [77, 56, 75, 32, 20], ⟨357, true, (146833/1000000)⟩⟩, ⟨.polynomial 9, [76, 23, 75, 57, 21], ⟨578, true, (31277/200000)⟩⟩, ⟨.polynomial 50, [11, 59, 75, 67, 50], ⟨139, true, (13789/125000)⟩⟩, ⟨.polynomial 52, [69, 28, 0, 62, 24], ⟨149, true, (100133/1000000)⟩⟩, ⟨.polynomial 14, [70, 79, 63, 81, 15, 7, 53], ⟨137, true, (36313/200000)⟩⟩, ⟨.polynomial 47, [69, 79, 68, 8, 5, 12, 57], ⟨168, true, (130729/1000000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (130729/1000000)⟩, ⟨137, true, (36313/200000)⟩, ⟨149, true, (100133/1000000)⟩, ⟨139, true, (13789/125000)⟩, ⟨578, true, (31277/200000)⟩, ⟨357, true, (146833/1000000)⟩, ⟨138, true, (5779/50000)⟩, ⟨16, true, (31069/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨168, true, (130729/1000000)⟩, ⟨137, true, (36313/200000)⟩, ⟨149, true, (100133/1000000)⟩, ⟨578, true, (31277/200000)⟩, ⟨357, true, (146833/1000000)⟩, ⟨16, true, (31069/200000)⟩, ⟨36, true, (13763/125000)⟩, ⟨15, true, (131871/1000000)⟩, ⟨239, true, (19659/62500)⟩, ⟨237, true, (332369/1000000)⟩, ⟨56, true, (163427/500000)⟩, ⟨48, true, (328493/1000000)⟩, ⟨13, true, (358433/1000000)⟩, ⟨17, true, (10807/100000)⟩, ⟨678, true, (149071/1000000)⟩, ⟨67, true, (70427/500000)⟩, ⟨37, true, (389007/1000000)⟩, ⟨236, true, (4017/31250)⟩, ⟨37, false, (636663/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 23, 36, 47, 48, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 53, [12, 40, 1, 47, 13, 17, 18], ⟨126, true, (100699/1000000)⟩⟩, ⟨.polynomial 22, [36, 14, 45, 35, 12, 34, 26], ⟨178, true, (7619/50000)⟩⟩, ⟨.polynomial 25, [8, 7, 39], ⟨13, true, (358449/1000000)⟩⟩, ⟨.polynomial 31, [8, 45, 3], ⟨18, true, (189537/500000)⟩⟩, ⟨.polynomial 54, [21, 3, 41], ⟨123, true, (322243/1000000)⟩⟩, ⟨.polynomial 33, [38, 8, 3], ⟨158, true, (80353/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [33, 10, 51, 22, 26, 30], ⟨78, false, (125257/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [33, 44, 12, 13, 51, 26, 1], ⟨568, true, (46503/200000)⟩⟩]
def state56 : List Endpoint := [⟨568, true, (46503/200000)⟩, ⟨78, false, (125257/200000)⟩, ⟨158, true, (80353/200000)⟩, ⟨123, true, (322243/1000000)⟩, ⟨18, true, (189537/500000)⟩, ⟨13, true, (358449/1000000)⟩, ⟨178, true, (7619/50000)⟩, ⟨126, true, (100699/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [32, 0, 50, 18, 15, 4], ⟨16, true, (19419/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 23, 51, 24, 57, 18, 50], ⟨236, true, (25709/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [33, 46, 49, 0, 32, 31], ⟨569, false, (156111/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [0, 39, 40, 42, 18, 2, 54], ⟨17, true, (4323/40000)⟩⟩]
def state57 : List Endpoint := [⟨17, true, (4323/40000)⟩, ⟨569, false, (156111/250000)⟩, ⟨236, true, (25709/200000)⟩, ⟨16, true, (19419/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-358449/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-328493/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-19659/62500),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-322243/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-100133/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-25709/200000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-19419/125000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-332369/1000000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-4323/40000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-146833/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-163427/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (358449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((358449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (328493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((328493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (19659/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((19659/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (322243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((322243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (100133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((100133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (25709/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((25709/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (19419/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((19419/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
  · have he := hb (⟨237, true, (332369/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((332369/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (4323/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((4323/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (146833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((146833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨56, true, (163427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((163427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(467537/1000000)), ((31/251),(124323/250000)), ((266879/500000),(220/251)), ((55807/125000),(220/251)), ((55807/125000),(220/251)), ((532463/1000000),(220/251)), ((261991/1000000),(110777/200000)), ((43301/200000),(1197/2500)), ((51219/200000),(706941/1000000)), ((564661/1000000),(220/251)), ((737063/1000000),1), ((31/251),(133067/250000)), ((31/251),(260199/500000)), ((704447/1000000),1)]

def box0 : Box := [((31/251),(467537/1000000)), ((31/251),(561951/1000000)), ((95207/200000),(220/251)), ((54781/125000),(220/251)), ((23343/55000),(220/251)), ((532463/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((737063/1000000),1), ((31/251),(274001/500000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(446507/1000000)⟩, ⟨1,0,false,(467537/1000000)⟩, ⟨1,2,true,(95207/200000)⟩, ⟨1,5,true,(532463/1000000)⟩, ⟨2,3,true,(54781/125000)⟩, ⟨2,11,false,(274001/500000)⟩, ⟨3,10,true,(737063/1000000)⟩, ⟨4,1,false,(561951/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(467537/1000000)), ((31/251),(101769/200000)), ((98231/200000),(220/251)), ((54781/125000),(220/251)), ((23343/55000),(220/251)), ((532463/1000000),(220/251)), ((103157/500000),(220/251)), ((170713/1000000),(629477/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((737063/1000000),1), ((31/251),(274001/500000)), ((31/251),(540061/1000000)), ((704447/1000000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(101769/200000)⟩, ⟨5,2,true,(98231/200000)⟩, ⟨6,13,true,(578367/1000000)⟩, ⟨7,13,true,(704447/1000000)⟩, ⟨8,7,true,(170713/1000000)⟩, ⟨9,7,false,(629477/1000000)⟩, ⟨9,12,false,(540061/1000000)⟩, ⟨10,6,true,(103157/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(467537/1000000)), ((31/251),(124323/250000)), ((125677/250000),(220/251)), ((54781/125000),(220/251)), ((23343/55000),(220/251)), ((532463/1000000),(220/251)), ((43301/200000),(599677/1000000)), ((170713/1000000),(141019/250000)), ((17941/125000),(364831/500000)), ((2207/5000),(220/251)), ((737063/1000000),1), ((31/251),(274001/500000)), ((31/251),(540061/1000000)), ((704447/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(599677/1000000)⟩, ⟨11,7,false,(141019/250000)⟩, ⟨12,6,true,(43301/200000)⟩, ⟨13,1,false,(124323/250000)⟩, ⟨13,2,true,(125677/250000)⟩, ⟨13,9,true,(2207/5000)⟩, ⟨14,8,true,(17941/125000)⟩, ⟨15,8,false,(364831/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(467537/1000000)), ((31/251),(124323/250000)), ((529671/1000000),(220/251)), ((54781/125000),(220/251)), ((54781/125000),(220/251)), ((532463/1000000),(220/251)), ((237543/1000000),(599677/1000000)), ((43301/200000),(141019/250000)), ((49247/200000),(180781/250000)), ((557333/1000000),(220/251)), ((737063/1000000),1), ((31/251),(274001/500000)), ((31/251),(540061/1000000)), ((704447/1000000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(82117/500000)⟩, ⟨17,6,true,(237543/1000000)⟩, ⟨18,8,false,(180781/250000)⟩, ⟨19,9,true,(557333/1000000)⟩, ⟨20,8,true,(49247/200000)⟩, ⟨21,7,true,(43301/200000)⟩, ⟨22,4,true,(54781/125000)⟩, ⟨23,2,true,(529671/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(467537/1000000)), ((31/251),(124323/250000)), ((266879/500000),(220/251)), ((55807/125000),(220/251)), ((54781/125000),(220/251)), ((532463/1000000),(220/251)), ((129963/500000),(110777/200000)), ((43301/200000),(532847/1000000)), ((49247/200000),(706941/1000000)), ((557333/1000000),(220/251)), ((737063/1000000),1), ((31/251),(134981/250000)), ((31/251),(260199/500000)), ((704447/1000000),1)]
def cutGroup4 : List Cut := [⟨0,2,true,(266879/500000)⟩, ⟨2,3,true,(55807/125000)⟩, ⟨3,11,false,(134981/250000)⟩, ⟨9,12,false,(260199/500000)⟩, ⟨11,6,false,(110777/200000)⟩, ⟨11,7,false,(532847/1000000)⟩, ⟨17,6,true,(129963/500000)⟩, ⟨18,8,false,(706941/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨19,9,true,(564661/1000000)⟩, ⟨24,7,false,(242727/500000)⟩, ⟨20,8,true,(127299/500000)⟩, ⟨22,4,true,(55807/125000)⟩, ⟨3,11,false,(133067/250000)⟩, ⟨17,6,true,(261991/1000000)⟩, ⟨24,7,false,(1197/2500)⟩, ⟨20,8,true,(51219/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAPR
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  exact coordinate_bounds p hs hstate57


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-171574600007/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((8205937894173/251000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-25825508941/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((1295877/78751250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4354452725253/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-23799878699/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1205002561/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-16004411894173/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2090882905523/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨23, false, (88364493/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (13990088582231/125500000000000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (4641666679603/15687500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52037905397/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52037905397/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (136273327/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((136273327/251000000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (25850556091501/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((25850556091501/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52037905397/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52037905397/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (88364493/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((88364493/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (57383409/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-57383409/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (13990088582231/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-13990088582231/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (114726673/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-114726673/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (4641666679603/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4641666679603/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 55, 50], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [58, 45, 57, 48, 13], ⟨15, true, (108693/1000000)⟩⟩, ⟨.polynomial 2, [59, 45, 56, 52, 10], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [63, 36, 60, 43, 8], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 4, [62, 36, 1, 41, 17], ⟨346, true, (113191/1000000)⟩⟩, ⟨.polynomial 5, [62, 37, 2, 39, 18], ⟨356, true, (42329/250000)⟩⟩, ⟨.polynomial 6, [48, 41, 46, 43, 12], ⟨138, true, (103721/1000000)⟩⟩, ⟨.polynomial 7, [64, 27, 56, 1, 16], ⟨357, true, (77957/500000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (77957/500000)⟩, ⟨138, true, (103721/1000000)⟩, ⟨356, true, (42329/250000)⟩, ⟨346, true, (113191/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨15, true, (108693/1000000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 41, 56, 2, 22], ⟨568, true, (81833/500000)⟩⟩, ⟨.polynomial 9, [58, 0, 57, 29, 18], ⟨578, true, (77447/500000)⟩⟩, ⟨.polynomial 10, [66, 38, 8, 47, 14], ⟨14, true, (145491/1000000)⟩⟩, ⟨.polynomial 11, [8, 34, 61, 43, 10], ⟨16, true, (4341/40000)⟩⟩, ⟨.polynomial 12, [8, 38, 60, 47, 22], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [50, 63, 45, 66, 8, 11, 27], ⟨146, true, (94567/500000)⟩⟩, ⟨.polynomial 14, [51, 63, 39, 71, 50, 12, 25], ⟨137, true, (34541/200000)⟩⟩, ⟨.polynomial 15, [47, 63, 45, 13, 8, 65, 29], ⟨168, true, (23637/200000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (23637/200000)⟩, ⟨137, true, (34541/200000)⟩, ⟨146, true, (94567/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨16, true, (4341/40000)⟩, ⟨14, true, (145491/1000000)⟩, ⟨578, true, (77447/500000)⟩, ⟨568, true, (81833/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 59, 2, 12, 48, 67, 23], ⟨346, true, (57663/500000)⟩⟩, ⟨.polynomial 17, [51, 60, 40, 13, 49, 65, 24], ⟨356, true, (178201/1000000)⟩⟩, ⟨.polynomial 18, [70, 11, 61, 55, 69, 50, 31], ⟨468, true, (118337/1000000)⟩⟩, ⟨.polynomial 19, [69, 44, 39, 8, 68, 5, 22], ⟨67, true, (105111/1000000)⟩⟩, ⟨.polynomial 20, [18, 44, 65, 47, 68, 45, 21], ⟨47, true, (12179/100000)⟩⟩, ⟨.polynomial 21, [47, 67, 69, 46, 72, 43, 32], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 22, [9, 2, 70, 53, 18, 42, 36], ⟨678, true, (23917/250000)⟩⟩, ⟨.polynomial 23, [20, 75, 6], ⟨34, true, (62313/200000)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (62313/200000)⟩, ⟨678, true, (23917/250000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (12179/100000)⟩, ⟨67, true, (105111/1000000)⟩, ⟨468, true, (118337/1000000)⟩, ⟨356, true, (178201/1000000)⟩, ⟨346, true, (57663/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 12, 56], ⟨13, true, (76191/250000)⟩⟩, ⟨.polynomial 25, [22, 5, 56], ⟨37, true, (6027/20000)⟩⟩, ⟨.polynomial 26, [5, 75, 53], ⟨45, true, (30779/100000)⟩⟩, ⟨.polynomial 27, [79, 70, 8], ⟨48, true, (304337/1000000)⟩⟩, ⟨.polynomial 28, [77, 8, 48], ⟨56, true, (291111/1000000)⟩⟩, ⟨.polynomial 29, [17, 72, 13], ⟨18, true, (31971/100000)⟩⟩, ⟨.polynomial 30, [10, 73, 7], ⟨78, true, (293779/1000000)⟩⟩, ⟨.polynomial 31, [53, 21, 9], ⟨158, true, (97893/250000)⟩⟩]
def state3 : List Endpoint := [⟨158, true, (97893/250000)⟩, ⟨78, true, (293779/1000000)⟩, ⟨18, true, (31971/100000)⟩, ⟨56, true, (291111/1000000)⟩, ⟨48, true, (304337/1000000)⟩, ⟨45, true, (30779/100000)⟩, ⟨37, true, (6027/20000)⟩, ⟨13, true, (76191/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [51, 41], ⟨59, true, (69279/500000)⟩⟩, ⟨.polynomial 33, [61], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [49, 17, 86, 31, 80, 19, 59], ⟨167, true, (50987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [49, 17, 6, 32, 10, 33], ⟨16, true, (14253/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 18, 7, 33, 8, 71, 62], ⟨468, true, (135967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [51, 29, 86, 11, 53, 42], ⟨237, false, (601773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [51, 70, 2, 35, 14, 75], ⟨346, true, (115401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 71, 3, 36, 87, 26, 7], ⟨568, true, (227707/1000000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (227707/1000000)⟩, ⟨346, true, (115401/1000000)⟩, ⟨237, false, (601773/1000000)⟩, ⟨468, true, (135967/1000000)⟩, ⟨16, true, (14253/125000)⟩, ⟨167, true, (50987/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (227707/1000000)⟩, ⟨346, true, (115401/1000000)⟩, ⟨237, false, (601773/1000000)⟩, ⟨468, true, (135967/1000000)⟩, ⟨16, true, (14253/125000)⟩, ⟨167, true, (50987/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨78, true, (293779/1000000)⟩, ⟨18, true, (31971/100000)⟩, ⟨56, true, (291111/1000000)⟩, ⟨48, true, (304337/1000000)⟩, ⟨45, true, (30779/100000)⟩, ⟨13, true, (76191/250000)⟩, ⟨34, true, (62313/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨67, true, (105111/1000000)⟩, ⟨356, true, (178201/1000000)⟩, ⟨168, true, (23637/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨138, true, (103721/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨15, true, (108693/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 24, 27, 33, 36, 37, 38, 40, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 65, 66, 67, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 83, 84, 86, 88, 89, 92, 97, 99, 100] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [35, 50, 4, 22, 8, 47, 15], ⟨678, true, (129219/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [32, 42, 17, 63, 65, 18], ⟨357, true, (157519/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [33, 43, 18, 64, 13, 47, 5], ⟨478, true, (138927/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [34, 44, 19, 65, 64, 3], ⟨578, true, (166459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [34, 4, 62, 14, 68, 25], ⟨36, true, (105919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [35, 5, 63, 15, 41, 24], ⟨356, false, (57491/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [36, 2, 14, 68, 36], ⟨78, false, (154259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 6, 65, 23, 73, 64, 63], ⟨236, true, (60517/500000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (60517/500000)⟩, ⟨78, false, (154259/250000)⟩, ⟨356, false, (57491/125000)⟩, ⟨36, true, (105919/1000000)⟩, ⟨578, true, (166459/1000000)⟩, ⟨478, true, (138927/1000000)⟩, ⟨357, true, (157519/1000000)⟩, ⟨678, true, (129219/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [10, 57, 63, 0, 73, 21, 68], ⟨16, true, (62863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 52, 53, 55, 23, 73, 22], ⟨37, true, (372603/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 53, 54, 56, 73, 20, 1], ⟨67, true, (132541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [38, 54, 55, 57, 22, 72, 20], ⟨78, true, (373717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [39, 55, 56, 58, 13, 29, 62], ⟨367, true, (111431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [40, 56, 57, 59, 65, 32, 33], ⟨378, true, (23911/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [40, 19, 55, 57, 68, 67, 15], ⟨347, true, (829/5000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 53, 54, 56, 38, 6, 74], ⟨17, true, (12579/125000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (12579/125000)⟩, ⟨347, true, (829/5000)⟩, ⟨378, true, (23911/250000)⟩, ⟨367, true, (111431/1000000)⟩, ⟨78, true, (373717/1000000)⟩, ⟨67, true, (132541/1000000)⟩, ⟨37, true, (372603/1000000)⟩, ⟨16, true, (62863/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [11, 79, 17], ⟨34, true, (3929/12500)⟩⟩, ⟨.polynomial 35, [53, 79, 15], ⟨37, false, (78247/125000)⟩⟩, ⟨.polynomial 36, [13, 9, 68], ⟨13, true, (64929/200000)⟩⟩, ⟨.polynomial 37, [82, 77, 22], ⟨48, true, (321967/1000000)⟩⟩, ⟨.polynomial 38, [82, 9, 61], ⟨56, true, (318541/1000000)⟩⟩, ⟨.polynomial 39, [51, 0, 79], ⟨568, false, (232477/500000)⟩⟩, ⟨.polynomial 40, [13, 80, 40], ⟨18, true, (336911/1000000)⟩⟩, ⟨.polynomial 41, [15, 78, 10], ⟨237, true, (65093/200000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (65093/200000)⟩, ⟨18, true, (336911/1000000)⟩, ⟨568, false, (232477/500000)⟩, ⟨56, true, (318541/1000000)⟩, ⟨48, true, (321967/1000000)⟩, ⟨13, true, (64929/200000)⟩, ⟨37, false, (78247/125000)⟩, ⟨34, true, (3929/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [67, 65, 29], ⟨156, true, (143987/500000)⟩⟩, ⟨.polynomial 1, [89, 84, 6, 32, 59], ⟨15, true, (65779/500000)⟩⟩, ⟨.polynomial 2, [90, 84, 47, 5, 56], ⟨36, true, (108961/1000000)⟩⟩, ⟨.polynomial 3, [93, 46, 91, 83, 55], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 4, [11, 78, 1, 81, 63], ⟨346, true, (14969/125000)⟩⟩, ⟨.polynomial 43, [80, 77, 48, 79, 23], ⟨138, true, (22443/200000)⟩⟩, ⟨.polynomial 44, [9, 48, 88, 5, 8], ⟨16, true, (138569/1000000)⟩⟩, ⟨.polynomial 12, [3, 76, 92, 83, 63], ⟨358, true, (97791/1000000)⟩⟩]
def state8 : List Endpoint := [⟨358, true, (97791/1000000)⟩, ⟨16, true, (138569/1000000)⟩, ⟨138, true, (22443/200000)⟩, ⟨346, true, (14969/125000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (108961/1000000)⟩, ⟨15, true, (65779/500000)⟩, ⟨156, true, (143987/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨358, true, (97791/1000000)⟩, ⟨16, true, (138569/1000000)⟩, ⟨138, true, (22443/200000)⟩, ⟨346, true, (14969/125000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (108961/1000000)⟩, ⟨15, true, (65779/500000)⟩, ⟨156, true, (143987/500000)⟩, ⟨237, true, (65093/200000)⟩, ⟨18, true, (336911/1000000)⟩, ⟨56, true, (318541/1000000)⟩, ⟨48, true, (321967/1000000)⟩, ⟨37, false, (78247/125000)⟩, ⟨17, true, (12579/125000)⟩, ⟨347, true, (829/5000)⟩, ⟨378, true, (23911/250000)⟩, ⟨367, true, (111431/1000000)⟩, ⟨78, true, (373717/1000000)⟩, ⟨67, true, (132541/1000000)⟩, ⟨37, true, (372603/1000000)⟩, ⟨578, true, (166459/1000000)⟩, ⟨478, true, (138927/1000000)⟩, ⟨357, true, (157519/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨45, true, (30779/100000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 28, 29, 30, 38, 39, 44, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [53, 10, 50, 25, 3, 6, 38], ⟨146, true, (108373/500000)⟩⟩, ⟨.polynomial 14, [54, 61, 47, 63, 15, 7, 36], ⟨137, true, (186757/1000000)⟩⟩, ⟨.polynomial 15, [52, 61, 51, 8, 4, 12, 40], ⟨168, true, (128377/1000000)⟩⟩, ⟨.polynomial 16, [56, 60, 2, 7, 53, 14, 34], ⟨346, true, (31091/250000)⟩⟩, ⟨.polynomial 17, [55, 61, 11, 8, 54, 63, 35], ⟨356, true, (179583/1000000)⟩⟩, ⟨.polynomial 20, [11, 26, 14, 53, 64, 51, 32], ⟨47, true, (691/5000)⟩⟩, ⟨.polynomial 21, [53, 19, 65, 52, 17, 51, 41], ⟨178, true, (75249/500000)⟩⟩, ⟨.polynomial 23, [12, 68, 3], ⟨34, true, (13053/40000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (13053/40000)⟩, ⟨178, true, (75249/500000)⟩, ⟨47, true, (691/5000)⟩, ⟨356, true, (179583/1000000)⟩, ⟨346, true, (31091/250000)⟩, ⟨168, true, (128377/1000000)⟩, ⟨137, true, (186757/1000000)⟩, ⟨146, true, (108373/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [13, 9, 58], ⟨13, true, (34053/100000)⟩⟩, ⟨.polynomial 26, [3, 69, 57], ⟨45, true, (1621/5000)⟩⟩, ⟨.polynomial 29, [11, 67, 7], ⟨18, true, (179973/500000)⟩⟩, ⟨.polynomial 31, [56, 31, 4], ⟨158, true, (409957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [51, 8, 73, 17, 25, 10, 58], ⟨167, true, (20941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [51, 8, 23, 18, 4, 19], ⟨16, true, (8757/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [52, 36, 74, 33, 18, 46], ⟨78, false, (1539/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 65, 1, 20, 74, 15, 3], ⟨568, true, (11667/50000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (11667/50000)⟩, ⟨78, false, (1539/2500)⟩, ⟨16, true, (8757/62500)⟩, ⟨167, true, (20941/200000)⟩, ⟨158, true, (409957/1000000)⟩, ⟨18, true, (179973/500000)⟩, ⟨45, true, (1621/5000)⟩, ⟨13, true, (34053/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 66, 2, 21, 33, 31, 9], ⟨678, true, (143883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 33, 35, 22, 28, 69, 38], ⟨468, true, (141753/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 61, 36, 78, 80, 13], ⟨357, true, (19721/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 62, 37, 79, 30, 66, 1], ⟨478, true, (35789/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [53, 63, 38, 80, 79, 4], ⟨578, true, (167477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [53, 5, 78, 31, 83, 25], ⟨36, true, (109173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [54, 6, 79, 32, 28, 11], ⟨16, true, (36193/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [55, 7, 80, 33, 61, 23], ⟨356, false, (214707/500000)⟩⟩]
def state11 : List Endpoint := [⟨356, false, (214707/500000)⟩, ⟨16, true, (36193/250000)⟩, ⟨36, true, (109173/1000000)⟩, ⟨578, true, (167477/1000000)⟩, ⟨478, true, (35789/250000)⟩, ⟨357, true, (19721/125000)⟩, ⟨468, true, (141753/1000000)⟩, ⟨678, true, (143883/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 7, 81, 42, 88, 32, 80], ⟨236, true, (64059/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 70, 71, 73, 17, 87, 16], ⟨37, true, (391739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 71, 72, 74, 87, 36, 3], ⟨67, true, (70251/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [56, 72, 73, 75, 23, 22, 77], ⟨367, true, (113203/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [57, 73, 74, 76, 10, 12, 25], ⟨678, true, (148647/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [57, 16, 72, 74, 83, 82, 25], ⟨347, true, (34317/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [56, 70, 71, 73, 36, 7, 88], ⟨17, true, (107239/1000000)⟩⟩, ⟨.polynomial 35, [69, 91, 12], ⟨37, false, (625727/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, false, (625727/1000000)⟩, ⟨17, true, (107239/1000000)⟩, ⟨347, true, (34317/200000)⟩, ⟨678, true, (148647/1000000)⟩, ⟨367, true, (113203/1000000)⟩, ⟨67, true, (70251/500000)⟩, ⟨37, true, (391739/1000000)⟩, ⟨236, true, (64059/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨37, false, (625727/1000000)⟩, ⟨17, true, (107239/1000000)⟩, ⟨347, true, (34317/200000)⟩, ⟨678, true, (148647/1000000)⟩, ⟨367, true, (113203/1000000)⟩, ⟨67, true, (70251/500000)⟩, ⟨37, true, (391739/1000000)⟩, ⟨236, true, (64059/500000)⟩, ⟨356, false, (214707/500000)⟩, ⟨16, true, (36193/250000)⟩, ⟨36, true, (109173/1000000)⟩, ⟨578, true, (167477/1000000)⟩, ⟨478, true, (35789/250000)⟩, ⟨357, true, (19721/125000)⟩, ⟨468, true, (141753/1000000)⟩, ⟨167, true, (20941/200000)⟩, ⟨45, true, (1621/5000)⟩, ⟨346, true, (31091/250000)⟩, ⟨168, true, (128377/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 22, 28, 29, 32, 36, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [10, 9, 47], ⟨13, true, (69389/200000)⟩⟩, ⟨.polynomial 37, [59, 55, 15], ⟨48, true, (327753/1000000)⟩⟩, ⟨.polynomial 38, [59, 7, 42], ⟨56, true, (163251/500000)⟩⟩, ⟨.polynomial 39, [32, 0, 57], ⟨568, false, (456993/1000000)⟩⟩, ⟨.polynomial 40, [13, 58, 22], ⟨18, true, (366149/1000000)⟩⟩, ⟨.polynomial 41, [12, 57, 9], ⟨237, true, (334321/1000000)⟩⟩, ⟨.polynomial 42, [48, 46, 21], ⟨156, true, (58141/200000)⟩⟩, ⟨.polynomial 1, [66, 62, 6, 29, 40], ⟨15, true, (135269/1000000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (135269/1000000)⟩, ⟨156, true, (58141/200000)⟩, ⟨237, true, (334321/1000000)⟩, ⟨18, true, (366149/1000000)⟩, ⟨568, false, (456993/1000000)⟩, ⟨56, true, (163251/500000)⟩, ⟨48, true, (327753/1000000)⟩, ⟨13, true, (69389/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 2, [67, 62, 28, 5, 37], ⟨36, true, (110061/1000000)⟩⟩, ⟨.polynomial 3, [70, 28, 68, 62, 36], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 43, [58, 56, 29, 57, 18], ⟨138, true, (24041/200000)⟩⟩, ⟨.polynomial 44, [8, 29, 65, 4, 7], ⟨16, true, (150879/1000000)⟩⟩, ⟨.polynomial 12, [2, 56, 68, 61, 43], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 13, [63, 10, 60, 29, 30, 5, 48], ⟨146, true, (223857/1000000)⟩⟩, ⟨.polynomial 14, [64, 71, 57, 73, 16, 6, 46], ⟨137, true, (188783/1000000)⟩⟩, ⟨.polynomial 15, [62, 71, 61, 7, 4, 12, 50], ⟨168, true, (66383/500000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (66383/500000)⟩, ⟨137, true, (188783/1000000)⟩, ⟨146, true, (223857/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨16, true, (150879/1000000)⟩, ⟨138, true, (24041/200000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (110061/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [66, 70, 2, 6, 63, 14, 44], ⟨346, true, (25201/200000)⟩⟩, ⟨.polynomial 17, [65, 71, 10, 7, 64, 73, 45], ⟨356, true, (179941/1000000)⟩⟩, ⟨.polynomial 20, [10, 30, 13, 63, 74, 61, 42], ⟨47, true, (142809/1000000)⟩⟩, ⟨.polynomial 21, [63, 20, 75, 62, 17, 61, 51], ⟨178, true, (19021/125000)⟩⟩, ⟨.polynomial 23, [11, 78, 3], ⟨34, true, (164533/500000)⟩⟩, ⟨.polynomial 24, [12, 9, 68], ⟨13, true, (17697/50000)⟩⟩, ⟨.polynomial 26, [3, 79, 67], ⟨45, true, (328809/1000000)⟩⟩, ⟨.polynomial 29, [11, 77, 7], ⟨18, true, (75329/200000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (75329/200000)⟩, ⟨45, true, (328809/1000000)⟩, ⟨13, true, (17697/50000)⟩, ⟨34, true, (164533/500000)⟩, ⟨178, true, (19021/125000)⟩, ⟨47, true, (142809/1000000)⟩, ⟨356, true, (179941/1000000)⟩, ⟨346, true, (25201/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [66, 35, 4], ⟨158, true, (82529/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 8, 83, 16, 26, 10, 68], ⟨167, true, (26489/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [61, 39, 83, 32, 16, 55], ⟨78, false, (12307/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 74, 15, 18, 83, 14, 2], ⟨568, true, (234309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [28, 32, 33, 19, 26, 77, 40], ⟨468, true, (36073/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [59, 69, 34, 86, 88, 11], ⟨357, true, (157833/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 70, 35, 87, 28, 74, 1], ⟨478, true, (144659/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [61, 71, 36, 88, 87, 3], ⟨578, true, (41913/250000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (41913/250000)⟩, ⟨478, true, (144659/1000000)⟩, ⟨357, true, (157833/1000000)⟩, ⟨468, true, (36073/250000)⟩, ⟨568, true, (234309/1000000)⟩, ⟨78, false, (12307/20000)⟩, ⟨167, true, (26489/250000)⟩, ⟨158, true, (82529/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨578, true, (41913/250000)⟩, ⟨478, true, (144659/1000000)⟩, ⟨357, true, (157833/1000000)⟩, ⟨468, true, (36073/250000)⟩, ⟨568, true, (234309/1000000)⟩, ⟨78, false, (12307/20000)⟩, ⟨167, true, (26489/250000)⟩, ⟨18, true, (75329/200000)⟩, ⟨45, true, (328809/1000000)⟩, ⟨13, true, (17697/50000)⟩, ⟨34, true, (164533/500000)⟩, ⟨356, true, (179941/1000000)⟩, ⟨346, true, (25201/200000)⟩, ⟨168, true, (66383/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨15, true, (135269/1000000)⟩, ⟨237, true, (334321/1000000)⟩, ⟨56, true, (163251/500000)⟩, ⟨678, true, (148647/1000000)⟩, ⟨67, true, (70251/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 19, 22, 24, 26, 29, 35, 37, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [28, 4, 52, 18, 57, 15], ⟨36, true, (6879/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [29, 5, 53, 19, 17, 8], ⟨16, true, (4833/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [30, 6, 54, 20, 35, 16], ⟨356, false, (105141/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 22, 55, 23, 62, 20, 54], ⟨236, true, (129471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 44, 45, 47, 14, 61, 13], ⟨37, true, (197919/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [31, 45, 46, 48, 61, 23, 3], ⟨67, true, (143559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [32, 46, 47, 49, 18, 17, 51], ⟨367, true, (56773/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 47, 48, 50, 10, 11, 20], ⟨678, true, (76067/500000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (76067/500000)⟩, ⟨367, true, (56773/500000)⟩, ⟨67, true, (143559/1000000)⟩, ⟨37, true, (197919/500000)⟩, ⟨236, true, (129471/1000000)⟩, ⟨356, false, (105141/250000)⟩, ⟨16, true, (4833/31250)⟩, ⟨36, true, (6879/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [33, 14, 46, 48, 57, 56, 20], ⟨347, true, (171821/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [32, 44, 45, 47, 25, 7, 62], ⟨17, true, (54691/500000)⟩⟩, ⟨.polynomial 35, [43, 65, 12], ⟨37, false, (312831/500000)⟩⟩, ⟨.polynomial 36, [10, 9, 56], ⟨13, true, (8943/25000)⟩⟩, ⟨.polynomial 37, [68, 64, 15], ⟨48, true, (82573/250000)⟩⟩, ⟨.polynomial 38, [68, 7, 51], ⟨56, true, (329559/1000000)⟩⟩, ⟨.polynomial 40, [12, 66, 27], ⟨18, true, (190211/500000)⟩⟩, ⟨.polynomial 41, [11, 65, 8], ⟨237, true, (336017/1000000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (336017/1000000)⟩, ⟨18, true, (190211/500000)⟩, ⟨56, true, (329559/1000000)⟩, ⟨48, true, (82573/250000)⟩, ⟨13, true, (8943/25000)⟩, ⟨37, false, (312831/500000)⟩, ⟨17, true, (54691/500000)⟩, ⟨347, true, (171821/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [56, 54, 22], ⟨156, true, (72989/250000)⟩⟩, ⟨.polynomial 1, [74, 70, 5, 39, 48], ⟨15, true, (137063/1000000)⟩⟩, ⟨.polynomial 2, [75, 70, 33, 4, 46], ⟨36, true, (55203/500000)⟩⟩, ⟨.polynomial 45, [1, 71, 5, 4, 47], ⟨16, true, (7879/50000)⟩⟩, ⟨.polynomial 43, [66, 64, 34, 65, 17], ⟨138, true, (61367/500000)⟩⟩, ⟨.polynomial 13, [69, 7, 66, 29, 33, 3, 54], ⟨146, true, (56613/250000)⟩⟩, ⟨.polynomial 14, [70, 77, 63, 79, 13, 4, 52], ⟨137, true, (47319/250000)⟩⟩, ⟨.polynomial 15, [68, 77, 67, 5, 2, 9, 56], ⟨168, true, (134327/1000000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (134327/1000000)⟩, ⟨137, true, (47319/250000)⟩, ⟨146, true, (56613/250000)⟩, ⟨138, true, (61367/500000)⟩, ⟨16, true, (7879/50000)⟩, ⟨36, true, (55203/500000)⟩, ⟨15, true, (137063/1000000)⟩, ⟨156, true, (72989/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [72, 76, 2, 39, 69, 11, 51], ⟨346, true, (1979/15625)⟩⟩, ⟨.polynomial 17, [71, 77, 8, 40, 70, 79, 52], ⟨356, true, (180103/1000000)⟩⟩, ⟨.polynomial 20, [8, 27, 11, 69, 80, 67, 50], ⟨47, true, (9061/62500)⟩⟩, ⟨.polynomial 21, [69, 17, 81, 68, 14, 67, 57], ⟨178, true, (152799/1000000)⟩⟩, ⟨.polynomial 23, [9, 84, 3], ⟨34, true, (165031/500000)⟩⟩, ⟨.polynomial 24, [10, 9, 74], ⟨13, true, (180493/500000)⟩⟩, ⟨.polynomial 26, [3, 85, 73], ⟨45, true, (10343/31250)⟩⟩, ⟨.polynomial 29, [11, 83, 7], ⟨18, true, (384907/1000000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (384907/1000000)⟩, ⟨45, true, (10343/31250)⟩, ⟨13, true, (180493/500000)⟩, ⟨34, true, (165031/500000)⟩, ⟨178, true, (152799/1000000)⟩, ⟨47, true, (9061/62500)⟩, ⟨356, true, (180103/1000000)⟩, ⟨346, true, (1979/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [72, 32, 4], ⟨158, true, (413451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [67, 8, 89, 14, 23, 10, 74], ⟨167, true, (106351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [67, 36, 89, 29, 49, 62], ⟨78, false, (123057/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 80, 15, 16, 89, 49, 2], ⟨568, true, (234609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [25, 29, 30, 17, 23, 83, 37], ⟨468, true, (145179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [66, 75, 31, 92, 94, 11], ⟨357, true, (78931/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [67, 76, 32, 93, 25, 80, 1], ⟨478, true, (72639/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 77, 33, 94, 93, 3], ⟨578, true, (83853/500000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (83853/500000)⟩, ⟨478, true, (72639/500000)⟩, ⟨357, true, (78931/500000)⟩, ⟨468, true, (145179/1000000)⟩, ⟨568, true, (234609/1000000)⟩, ⟨78, false, (123057/200000)⟩, ⟨167, true, (106351/1000000)⟩, ⟨158, true, (413451/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨578, true, (83853/500000)⟩, ⟨478, true, (72639/500000)⟩, ⟨357, true, (78931/500000)⟩, ⟨468, true, (145179/1000000)⟩, ⟨568, true, (234609/1000000)⟩, ⟨78, false, (123057/200000)⟩, ⟨167, true, (106351/1000000)⟩, ⟨18, true, (384907/1000000)⟩, ⟨45, true, (10343/31250)⟩, ⟨13, true, (180493/500000)⟩, ⟨34, true, (165031/500000)⟩, ⟨356, true, (180103/1000000)⟩, ⟨346, true, (1979/15625)⟩, ⟨168, true, (134327/1000000)⟩, ⟨36, true, (55203/500000)⟩, ⟨15, true, (137063/1000000)⟩, ⟨237, true, (336017/1000000)⟩, ⟨56, true, (329559/1000000)⟩, ⟨678, true, (76067/500000)⟩, ⟨67, true, (143559/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 21, 22, 24, 26, 32, 34, 54, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [29, 4, 53, 17, 15, 7], ⟨16, true, (79633/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [30, 5, 54, 18, 35, 21], ⟨356, false, (208583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 20, 55, 21, 62, 18, 54], ⟨236, true, (129731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 44, 45, 47, 13, 61, 12], ⟨37, true, (3977/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [31, 45, 46, 48, 61, 21, 3], ⟨67, true, (18109/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [32, 46, 47, 49, 17, 16, 51], ⟨367, true, (22737/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 47, 48, 50, 9, 10, 19], ⟨678, true, (153363/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [33, 13, 46, 48, 57, 56, 19], ⟨347, true, (34383/200000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (34383/200000)⟩, ⟨678, true, (153363/1000000)⟩, ⟨367, true, (22737/200000)⟩, ⟨67, true, (18109/125000)⟩, ⟨37, true, (3977/10000)⟩, ⟨236, true, (129731/1000000)⟩, ⟨356, false, (208583/500000)⟩, ⟨16, true, (79633/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [32, 44, 45, 47, 23, 7, 62], ⟨17, true, (110391/1000000)⟩⟩, ⟨.polynomial 35, [43, 65, 11], ⟨37, false, (625633/1000000)⟩⟩, ⟨.polynomial 36, [24, 9, 56], ⟨13, true, (22667/62500)⟩⟩, ⟨.polynomial 37, [68, 64, 14], ⟨48, true, (331179/1000000)⟩⟩, ⟨.polynomial 38, [68, 7, 51], ⟨56, true, (41359/125000)⟩⟩, ⟨.polynomial 40, [12, 66, 26], ⟨18, true, (386593/1000000)⟩⟩, ⟨.polynomial 41, [11, 65, 8], ⟨237, true, (10513/31250)⟩⟩, ⟨.polynomial 42, [56, 54, 21], ⟨156, true, (292351/1000000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (292351/1000000)⟩, ⟨237, true, (10513/31250)⟩, ⟨18, true, (386593/1000000)⟩, ⟨56, true, (41359/125000)⟩, ⟨48, true, (331179/1000000)⟩, ⟨13, true, (22667/62500)⟩, ⟨37, false, (625633/1000000)⟩, ⟨17, true, (110391/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [74, 70, 5, 39, 48], ⟨15, true, (137887/1000000)⟩⟩, ⟨.polynomial 2, [75, 70, 38, 4, 46], ⟨36, true, (13819/125000)⟩⟩, ⟨.polynomial 45, [1, 71, 5, 4, 47], ⟨16, true, (160567/1000000)⟩⟩, ⟨.polynomial 43, [66, 64, 39, 65, 17], ⟨138, true, (61867/500000)⟩⟩, ⟨.polynomial 13, [69, 7, 66, 28, 32, 3, 54], ⟨146, true, (227587/1000000)⟩⟩, ⟨.polynomial 14, [70, 77, 63, 79, 13, 4, 52], ⟨137, true, (379/2000)⟩⟩, ⟨.polynomial 15, [68, 77, 67, 5, 2, 9, 56], ⟨168, true, (5399/40000)⟩⟩, ⟨.polynomial 16, [72, 76, 2, 44, 69, 11, 51], ⟨346, true, (126913/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (126913/1000000)⟩, ⟨168, true, (5399/40000)⟩, ⟨137, true, (379/2000)⟩, ⟨146, true, (227587/1000000)⟩, ⟨138, true, (61867/500000)⟩, ⟨16, true, (160567/1000000)⟩, ⟨36, true, (13819/125000)⟩, ⟨15, true, (137887/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [71, 77, 8, 45, 70, 79, 52], ⟨356, true, (36031/200000)⟩⟩, ⟨.polynomial 20, [8, 26, 11, 69, 80, 67, 50], ⟨47, true, (145919/1000000)⟩⟩, ⟨.polynomial 21, [69, 17, 81, 68, 14, 67, 57], ⟨178, true, (30611/200000)⟩⟩, ⟨.polynomial 23, [9, 84, 3], ⟨34, true, (66093/200000)⟩⟩, ⟨.polynomial 24, [10, 9, 74], ⟨13, true, (364119/1000000)⟩⟩, ⟨.polynomial 26, [3, 85, 73], ⟨45, true, (331919/1000000)⟩⟩, ⟨.polynomial 29, [11, 83, 7], ⟨18, true, (194271/500000)⟩⟩, ⟨.polynomial 31, [72, 31, 4], ⟨158, true, (413761/1000000)⟩⟩]
def state25 : List Endpoint := [⟨158, true, (413761/1000000)⟩, ⟨18, true, (194271/500000)⟩, ⟨45, true, (331919/1000000)⟩, ⟨13, true, (364119/1000000)⟩, ⟨34, true, (66093/200000)⟩, ⟨178, true, (30611/200000)⟩, ⟨47, true, (145919/1000000)⟩, ⟨356, true, (36031/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [67, 8, 89, 14, 23, 10, 74], ⟨167, true, (106537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [67, 35, 89, 29, 54, 62], ⟨78, false, (76907/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 80, 15, 16, 89, 54, 2], ⟨568, true, (234731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [25, 29, 30, 17, 23, 83, 36], ⟨468, true, (145517/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [66, 75, 31, 92, 94, 11], ⟨357, true, (9867/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [67, 76, 32, 93, 25, 80, 1], ⟨478, true, (145499/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 77, 33, 94, 93, 3], ⟨578, true, (10483/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [68, 4, 92, 26, 22, 8], ⟨16, true, (161303/1000000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (161303/1000000)⟩, ⟨578, true, (10483/62500)⟩, ⟨478, true, (145499/1000000)⟩, ⟨357, true, (9867/62500)⟩, ⟨468, true, (145517/1000000)⟩, ⟨568, true, (234731/1000000)⟩, ⟨78, false, (76907/125000)⟩, ⟨167, true, (106537/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨16, true, (161303/1000000)⟩, ⟨578, true, (10483/62500)⟩, ⟨478, true, (145499/1000000)⟩, ⟨357, true, (9867/62500)⟩, ⟨468, true, (145517/1000000)⟩, ⟨568, true, (234731/1000000)⟩, ⟨78, false, (76907/125000)⟩, ⟨167, true, (106537/1000000)⟩, ⟨45, true, (331919/1000000)⟩, ⟨13, true, (364119/1000000)⟩, ⟨34, true, (66093/200000)⟩, ⟨356, true, (36031/200000)⟩, ⟨346, true, (126913/1000000)⟩, ⟨168, true, (5399/40000)⟩, ⟨36, true, (13819/125000)⟩, ⟨15, true, (137887/1000000)⟩, ⟨237, true, (10513/31250)⟩, ⟨56, true, (41359/125000)⟩, ⟨678, true, (153363/1000000)⟩, ⟨67, true, (18109/125000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 16, 17, 22, 23, 25, 27, 33, 35, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [29, 5, 53, 17, 34, 20], ⟨356, false, (415707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 19, 54, 20, 61, 17, 53], ⟨236, true, (129793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 43, 44, 46, 12, 60, 11], ⟨37, true, (398501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 44, 45, 47, 60, 20, 3], ⟨67, true, (72723/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [31, 45, 46, 48, 16, 15, 50], ⟨367, true, (56869/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 46, 47, 49, 9, 10, 18], ⟨678, true, (38467/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [32, 13, 45, 47, 56, 55, 18], ⟨347, true, (10747/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [31, 43, 44, 46, 22, 7, 61], ⟨17, true, (55421/500000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (55421/500000)⟩, ⟨347, true, (10747/62500)⟩, ⟨678, true, (38467/250000)⟩, ⟨367, true, (56869/500000)⟩, ⟨67, true, (72723/500000)⟩, ⟨37, true, (398501/1000000)⟩, ⟨236, true, (129793/1000000)⟩, ⟨356, false, (415707/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [42, 64, 11], ⟨37, false, (625623/1000000)⟩⟩, ⟨.polynomial 36, [23, 9, 55], ⟨13, true, (72971/200000)⟩⟩, ⟨.polynomial 37, [67, 63, 14], ⟨48, true, (331517/1000000)⟩⟩, ⟨.polynomial 38, [67, 7, 50], ⟨56, true, (165723/500000)⟩⟩, ⟨.polynomial 40, [12, 65, 25], ⟨18, true, (194639/500000)⟩⟩, ⟨.polynomial 41, [11, 64, 8], ⟨237, true, (336531/1000000)⟩⟩, ⟨.polynomial 42, [55, 53, 21], ⟨156, true, (292537/1000000)⟩⟩, ⟨.polynomial 1, [73, 69, 5, 38, 47], ⟨15, true, (553/4000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (553/4000)⟩, ⟨156, true, (292537/1000000)⟩, ⟨237, true, (336531/1000000)⟩, ⟨18, true, (194639/500000)⟩, ⟨56, true, (165723/500000)⟩, ⟨48, true, (331517/1000000)⟩, ⟨13, true, (72971/200000)⟩, ⟨37, false, (625623/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 2, [74, 69, 37, 4, 45], ⟨36, true, (13827/125000)⟩⟩, ⟨.polynomial 45, [1, 70, 5, 4, 46], ⟨16, true, (80937/500000)⟩⟩, ⟨.polynomial 43, [65, 63, 38, 64, 17], ⟨138, true, (15521/125000)⟩⟩, ⟨.polynomial 13, [68, 7, 65, 27, 31, 3, 53], ⟨146, true, (2851/12500)⟩⟩, ⟨.polynomial 14, [69, 76, 62, 78, 13, 4, 51], ⟨137, true, (94799/500000)⟩⟩, ⟨.polynomial 15, [67, 76, 66, 5, 2, 9, 55], ⟨168, true, (135259/1000000)⟩⟩, ⟨.polynomial 16, [71, 75, 2, 43, 68, 11, 50], ⟨346, true, (63509/500000)⟩⟩, ⟨.polynomial 17, [70, 76, 8, 44, 69, 78, 51], ⟨356, true, (180179/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (180179/1000000)⟩, ⟨346, true, (63509/500000)⟩, ⟨168, true, (135259/1000000)⟩, ⟨137, true, (94799/500000)⟩, ⟨146, true, (2851/12500)⟩, ⟨138, true, (15521/125000)⟩, ⟨16, true, (80937/500000)⟩, ⟨36, true, (13827/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [8, 26, 11, 68, 79, 66, 49], ⟨47, true, (73161/500000)⟩⟩, ⟨.polynomial 21, [68, 17, 80, 67, 14, 66, 56], ⟨178, true, (153161/1000000)⟩⟩, ⟨.polynomial 23, [9, 83, 3], ⟨34, true, (165317/500000)⟩⟩, ⟨.polynomial 24, [10, 9, 73], ⟨13, true, (36549/100000)⟩⟩, ⟨.polynomial 26, [3, 84, 72], ⟨45, true, (166161/500000)⟩⟩, ⟨.polynomial 29, [11, 82, 7], ⟨18, true, (390133/1000000)⟩⟩, ⟨.polynomial 31, [71, 31, 4], ⟨158, true, (413889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 8, 88, 14, 23, 10, 73], ⟨167, true, (106619/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (106619/1000000)⟩, ⟨158, true, (413889/1000000)⟩, ⟨18, true, (390133/1000000)⟩, ⟨45, true, (166161/500000)⟩, ⟨13, true, (36549/100000)⟩, ⟨34, true, (165317/500000)⟩, ⟨178, true, (153161/1000000)⟩, ⟨47, true, (73161/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 35, 88, 29, 53, 61], ⟨78, false, (307623/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 79, 15, 16, 88, 53, 2], ⟨568, true, (234783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [25, 29, 30, 17, 23, 82, 36], ⟨468, true, (36411/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 74, 31, 91, 93, 11], ⟨357, true, (39469/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 75, 32, 92, 25, 79, 1], ⟨478, true, (145583/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 76, 33, 93, 92, 3], ⟨578, true, (167737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [67, 4, 91, 26, 22, 8], ⟨16, true, (162197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [68, 5, 92, 27, 73, 59], ⟨356, false, (415069/1000000)⟩⟩]
def state31 : List Endpoint := [⟨356, false, (415069/1000000)⟩, ⟨16, true, (162197/1000000)⟩, ⟨578, true, (167737/1000000)⟩, ⟨478, true, (145583/1000000)⟩, ⟨357, true, (39469/250000)⟩, ⟨468, true, (36411/250000)⟩, ⟨568, true, (234783/1000000)⟩, ⟨78, false, (307623/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨356, false, (415069/1000000)⟩, ⟨16, true, (162197/1000000)⟩, ⟨578, true, (167737/1000000)⟩, ⟨478, true, (145583/1000000)⟩, ⟨357, true, (39469/250000)⟩, ⟨468, true, (36411/250000)⟩, ⟨568, true, (234783/1000000)⟩, ⟨78, false, (307623/500000)⟩, ⟨167, true, (106619/1000000)⟩, ⟨45, true, (166161/500000)⟩, ⟨13, true, (36549/100000)⟩, ⟨34, true, (165317/500000)⟩, ⟨356, true, (180179/1000000)⟩, ⟨346, true, (63509/500000)⟩, ⟨168, true, (135259/1000000)⟩, ⟨36, true, (13827/125000)⟩, ⟨15, true, (553/4000)⟩, ⟨237, true, (336531/1000000)⟩, ⟨56, true, (165723/500000)⟩, ⟨678, true, (38467/250000)⟩, ⟨67, true, (72723/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 16, 17, 18, 23, 24, 26, 28, 34, 36, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 19, 54, 20, 61, 17, 53], ⟨236, true, (129811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 43, 44, 46, 12, 60, 11], ⟨37, true, (398847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 44, 45, 47, 60, 20, 3], ⟨67, true, (145697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [31, 45, 46, 48, 16, 15, 50], ⟨367, true, (711/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 46, 47, 49, 9, 10, 18], ⟨678, true, (30817/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [32, 13, 45, 47, 56, 55, 18], ⟨347, true, (171967/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [31, 43, 44, 46, 22, 7, 61], ⟨17, true, (111041/1000000)⟩⟩, ⟨.polynomial 35, [42, 64, 11], ⟨37, false, (625619/1000000)⟩⟩]
def state32 : List Endpoint := [⟨37, false, (625619/1000000)⟩, ⟨17, true, (111041/1000000)⟩, ⟨347, true, (171967/1000000)⟩, ⟨678, true, (30817/200000)⟩, ⟨367, true, (711/6250)⟩, ⟨67, true, (145697/1000000)⟩, ⟨37, true, (398847/1000000)⟩, ⟨236, true, (129811/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [23, 9, 55], ⟨13, true, (365813/1000000)⟩⟩, ⟨.polynomial 37, [67, 63, 14], ⟨48, true, (82911/250000)⟩⟩, ⟨.polynomial 38, [67, 7, 50], ⟨56, true, (331697/1000000)⟩⟩, ⟨.polynomial 40, [12, 65, 25], ⟨18, true, (48807/125000)⟩⟩, ⟨.polynomial 41, [11, 64, 8], ⟨237, true, (336571/1000000)⟩⟩, ⟨.polynomial 42, [55, 53, 21], ⟨156, true, (292619/1000000)⟩⟩, ⟨.polynomial 1, [73, 69, 5, 38, 47], ⟨15, true, (13841/100000)⟩⟩, ⟨.polynomial 2, [74, 69, 37, 4, 45], ⟨36, true, (27661/250000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (27661/250000)⟩, ⟨15, true, (13841/100000)⟩, ⟨156, true, (292619/1000000)⟩, ⟨237, true, (336571/1000000)⟩, ⟨18, true, (48807/125000)⟩, ⟨56, true, (331697/1000000)⟩, ⟨48, true, (82911/250000)⟩, ⟨13, true, (365813/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [1, 70, 5, 4, 46], ⟨16, true, (10153/62500)⟩⟩, ⟨.polynomial 43, [65, 63, 38, 64, 17], ⟨138, true, (124359/1000000)⟩⟩, ⟨.polynomial 13, [68, 7, 65, 27, 31, 3, 53], ⟨146, true, (228293/1000000)⟩⟩, ⟨.polynomial 14, [69, 76, 62, 78, 13, 4, 51], ⟨137, true, (4741/25000)⟩⟩, ⟨.polynomial 15, [67, 76, 66, 5, 2, 9, 55], ⟨168, true, (16923/125000)⟩⟩, ⟨.polynomial 16, [71, 75, 2, 43, 68, 11, 50], ⟨346, true, (63531/500000)⟩⟩, ⟨.polynomial 17, [70, 76, 8, 44, 69, 78, 51], ⟨356, true, (18019/100000)⟩⟩, ⟨.polynomial 20, [8, 26, 11, 68, 79, 66, 49], ⟨47, true, (146497/1000000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (146497/1000000)⟩, ⟨356, true, (18019/100000)⟩, ⟨346, true, (63531/500000)⟩, ⟨168, true, (16923/125000)⟩, ⟨137, true, (4741/25000)⟩, ⟨146, true, (228293/1000000)⟩, ⟨138, true, (124359/1000000)⟩, ⟨16, true, (10153/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 21, [68, 17, 80, 67, 14, 66, 56], ⟨178, true, (30641/200000)⟩⟩, ⟨.polynomial 23, [9, 83, 3], ⟨34, true, (165353/500000)⟩⟩, ⟨.polynomial 24, [10, 9, 73], ⟨13, true, (91523/250000)⟩⟩, ⟨.polynomial 26, [3, 84, 72], ⟨45, true, (332497/1000000)⟩⟩, ⟨.polynomial 29, [11, 82, 7], ⟨18, true, (24427/62500)⟩⟩, ⟨.polynomial 31, [71, 31, 4], ⟨158, true, (206971/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 8, 88, 14, 23, 10, 73], ⟨167, true, (3333/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 35, 88, 29, 53, 61], ⟨78, false, (307621/500000)⟩⟩]
def state35 : List Endpoint := [⟨78, false, (307621/500000)⟩, ⟨167, true, (3333/31250)⟩, ⟨158, true, (206971/500000)⟩, ⟨18, true, (24427/62500)⟩, ⟨45, true, (332497/1000000)⟩, ⟨13, true, (91523/250000)⟩, ⟨34, true, (165353/500000)⟩, ⟨178, true, (30641/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨78, false, (307621/500000)⟩, ⟨167, true, (3333/31250)⟩, ⟨158, true, (206971/500000)⟩, ⟨18, true, (24427/62500)⟩, ⟨45, true, (332497/1000000)⟩, ⟨13, true, (91523/250000)⟩, ⟨34, true, (165353/500000)⟩, ⟨356, true, (18019/100000)⟩, ⟨346, true, (63531/500000)⟩, ⟨168, true, (16923/125000)⟩, ⟨16, true, (10153/62500)⟩, ⟨36, true, (27661/250000)⟩, ⟨15, true, (13841/100000)⟩, ⟨237, true, (336571/1000000)⟩, ⟨56, true, (331697/1000000)⟩, ⟨48, true, (82911/250000)⟩, ⟨37, false, (625619/1000000)⟩, ⟨678, true, (30817/200000)⟩, ⟨367, true, (711/6250)⟩, ⟨67, true, (145697/1000000)⟩, ⟨478, true, (145583/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52037905397/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 16, 17, 19, 21, 22, 24, 27, 28, 29, 35, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [34, 47, 10, 11, 56, 21, 2], ⟨568, true, (46961/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 19, 20, 12, 16, 50, 21], ⟨468, true, (145693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [33, 42, 21, 59, 61, 9], ⟨357, true, (78939/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 43, 22, 60, 18, 47, 1], ⟨478, true, (29123/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [35, 44, 23, 61, 60, 3], ⟨578, true, (167741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [35, 4, 59, 19, 17, 8], ⟨16, true, (16259/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [36, 5, 60, 20, 41, 27], ⟨356, false, (414789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 24, 61, 26, 68, 20, 60], ⟨236, true, (64909/500000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (64909/500000)⟩, ⟨356, false, (414789/1000000)⟩, ⟨16, true, (16259/100000)⟩, ⟨578, true, (167741/1000000)⟩, ⟨478, true, (29123/200000)⟩, ⟨357, true, (78939/500000)⟩, ⟨468, true, (145693/1000000)⟩, ⟨568, true, (46961/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 50, 51, 53, 14, 67, 13], ⟨37, true, (199499/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 51, 52, 54, 67, 23, 3], ⟨67, true, (9113/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [38, 52, 53, 55, 18, 17, 57], ⟨367, true, (113769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [39, 53, 54, 56, 9, 10, 20], ⟨678, true, (7709/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [39, 13, 52, 54, 63, 62, 20], ⟨347, true, (171973/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [38, 50, 51, 53, 25, 7, 68], ⟨17, true, (13891/125000)⟩⟩, ⟨.polynomial 35, [49, 71, 11], ⟨37, false, (625617/1000000)⟩⟩, ⟨.polynomial 36, [26, 9, 62], ⟨13, true, (183117/500000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (183117/500000)⟩, ⟨37, false, (625617/1000000)⟩, ⟨17, true, (13891/125000)⟩, ⟨347, true, (171973/1000000)⟩, ⟨678, true, (7709/50000)⟩, ⟨367, true, (113769/1000000)⟩, ⟨67, true, (9113/62500)⟩, ⟨37, true, (199499/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [74, 70, 14], ⟨48, true, (331693/1000000)⟩⟩, ⟨.polynomial 38, [74, 7, 57], ⟨56, true, (10369/31250)⟩⟩, ⟨.polynomial 40, [12, 72, 27], ⟨18, true, (195487/500000)⟩⟩, ⟨.polynomial 41, [11, 71, 8], ⟨237, true, (336587/1000000)⟩⟩, ⟨.polynomial 42, [62, 60, 21], ⟨156, true, (18291/62500)⟩⟩, ⟨.polynomial 1, [80, 76, 5, 45, 54], ⟨15, true, (1731/12500)⟩⟩, ⟨.polynomial 2, [81, 76, 44, 4, 52], ⟨36, true, (1729/15625)⟩⟩, ⟨.polynomial 45, [1, 77, 5, 4, 53], ⟨16, true, (162701/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (162701/1000000)⟩, ⟨36, true, (1729/15625)⟩, ⟨15, true, (1731/12500)⟩, ⟨156, true, (18291/62500)⟩, ⟨237, true, (336587/1000000)⟩, ⟨18, true, (195487/500000)⟩, ⟨56, true, (10369/31250)⟩, ⟨48, true, (331693/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 43, [72, 70, 45, 71, 17], ⟨138, true, (124443/1000000)⟩⟩, ⟨.polynomial 13, [75, 7, 72, 29, 33, 3, 60], ⟨146, true, (228387/1000000)⟩⟩, ⟨.polynomial 14, [76, 83, 69, 85, 13, 4, 58], ⟨137, true, (189659/1000000)⟩⟩, ⟨.polynomial 15, [74, 83, 73, 5, 2, 9, 62], ⟨168, true, (135439/1000000)⟩⟩, ⟨.polynomial 16, [78, 82, 2, 50, 75, 11, 57], ⟨346, true, (3177/25000)⟩⟩, ⟨.polynomial 17, [77, 83, 8, 51, 76, 85, 58], ⟨356, true, (90097/500000)⟩⟩, ⟨.polynomial 20, [8, 26, 11, 75, 86, 73, 56], ⟨47, true, (146573/1000000)⟩⟩, ⟨.polynomial 21, [75, 17, 87, 74, 14, 73, 63], ⟨178, true, (153223/1000000)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (153223/1000000)⟩, ⟨47, true, (146573/1000000)⟩, ⟨356, true, (90097/500000)⟩, ⟨346, true, (3177/25000)⟩, ⟨168, true, (135439/1000000)⟩, ⟨137, true, (189659/1000000)⟩, ⟨146, true, (228387/1000000)⟩, ⟨138, true, (124443/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨178, true, (153223/1000000)⟩, ⟨47, true, (146573/1000000)⟩, ⟨356, true, (90097/500000)⟩, ⟨346, true, (3177/25000)⟩, ⟨168, true, (135439/1000000)⟩, ⟨137, true, (189659/1000000)⟩, ⟨16, true, (162701/1000000)⟩, ⟨36, true, (1729/15625)⟩, ⟨15, true, (1731/12500)⟩, ⟨237, true, (336587/1000000)⟩, ⟨56, true, (10369/31250)⟩, ⟨48, true, (331693/1000000)⟩, ⟨37, false, (625617/1000000)⟩, ⟨17, true, (13891/125000)⟩, ⟨678, true, (7709/50000)⟩, ⟨367, true, (113769/1000000)⟩, ⟨67, true, (9113/62500)⟩, ⟨37, true, (199499/500000)⟩, ⟨578, true, (167741/1000000)⟩, ⟨478, true, (29123/200000)⟩, ⟨357, true, (78939/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (25850556091501/50200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52037905397/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 22, 23, 27, 28, 29, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [7, 55, 3], ⟨34, true, (20671/62500)⟩⟩, ⟨.polynomial 24, [8, 7, 46], ⟨13, true, (366357/1000000)⟩⟩, ⟨.polynomial 26, [3, 56, 45], ⟨45, true, (332573/1000000)⟩⟩, ⟨.polynomial 29, [9, 54, 7], ⟨18, true, (19557/50000)⟩⟩, ⟨.polynomial 31, [44, 22, 4], ⟨158, true, (103491/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [39, 8, 60, 12, 18, 10, 46], ⟨167, true, (6667/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [39, 26, 60, 23, 28, 34], ⟨78, false, (15381/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [39, 52, 13, 14, 60, 28, 2], ⟨568, true, (117407/500000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (117407/500000)⟩, ⟨78, false, (15381/25000)⟩, ⟨167, true, (6667/62500)⟩, ⟨158, true, (103491/250000)⟩, ⟨18, true, (19557/50000)⟩, ⟨45, true, (332573/1000000)⟩, ⟨13, true, (366357/1000000)⟩, ⟨34, true, (20671/62500)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [20, 23, 24, 15, 19, 55, 27], ⟨468, true, (9107/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [38, 47, 25, 63, 65, 11], ⟨357, true, (157879/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [39, 48, 26, 64, 21, 52, 1], ⟨478, true, (145627/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [40, 49, 27, 65, 64, 3], ⟨578, true, (167743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [40, 4, 63, 22, 20, 8], ⟨16, true, (40691/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [41, 5, 64, 23, 46, 34], ⟨356, false, (207333/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 28, 65, 30, 72, 23, 64], ⟨236, true, (6491/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 55, 56, 58, 14, 71, 13], ⟨37, true, (399063/1000000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (399063/1000000)⟩, ⟨236, true, (6491/50000)⟩, ⟨356, false, (207333/500000)⟩, ⟨16, true, (40691/250000)⟩, ⟨578, true, (167743/1000000)⟩, ⟨478, true, (145627/1000000)⟩, ⟨357, true, (157879/1000000)⟩, ⟨468, true, (9107/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 56, 57, 59, 71, 26, 3], ⟨67, true, (2279/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [43, 57, 58, 60, 20, 19, 62], ⟨367, true, (113773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 58, 59, 61, 9, 10, 22], ⟨678, true, (154221/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 54, 55, 57, 27, 6, 71], ⟨17, true, (55583/500000)⟩⟩, ⟨.polynomial 35, [53, 74, 10], ⟨37, false, (39101/62500)⟩⟩, ⟨.polynomial 36, [28, 8, 66], ⟨13, true, (18321/50000)⟩⟩, ⟨.polynomial 37, [77, 73, 13], ⟨48, true, (5183/15625)⟩⟩, ⟨.polynomial 38, [77, 6, 61], ⟨56, true, (20741/62500)⟩⟩]
def state42 : List Endpoint := [⟨56, true, (20741/62500)⟩, ⟨48, true, (5183/15625)⟩, ⟨13, true, (18321/50000)⟩, ⟨37, false, (39101/62500)⟩, ⟨17, true, (55583/500000)⟩, ⟨678, true, (154221/1000000)⟩, ⟨367, true, (113773/1000000)⟩, ⟨67, true, (2279/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 40, [11, 75, 28], ⟨18, true, (391203/1000000)⟩⟩, ⟨.polynomial 41, [10, 74, 7], ⟨237, true, (336593/1000000)⟩⟩, ⟨.polynomial 42, [66, 64, 20], ⟨156, true, (4573/15625)⟩⟩, ⟨.polynomial 1, [83, 79, 5, 51, 58], ⟨15, true, (138511/1000000)⟩⟩, ⟨.polynomial 2, [84, 79, 50, 4, 56], ⟨36, true, (55331/500000)⟩⟩, ⟨.polynomial 45, [1, 80, 5, 4, 57], ⟨16, true, (40703/250000)⟩⟩, ⟨.polynomial 43, [76, 74, 51, 75, 16], ⟨138, true, (389/3125)⟩⟩, ⟨.polynomial 13, [79, 7, 76, 28, 34, 3, 64], ⟨146, true, (228427/1000000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (228427/1000000)⟩, ⟨138, true, (389/3125)⟩, ⟨16, true, (40703/250000)⟩, ⟨36, true, (55331/500000)⟩, ⟨15, true, (138511/1000000)⟩, ⟨156, true, (4573/15625)⟩, ⟨237, true, (336593/1000000)⟩, ⟨18, true, (391203/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨146, true, (228427/1000000)⟩, ⟨138, true, (389/3125)⟩, ⟨16, true, (40703/250000)⟩, ⟨36, true, (55331/500000)⟩, ⟨15, true, (138511/1000000)⟩, ⟨156, true, (4573/15625)⟩, ⟨237, true, (336593/1000000)⟩, ⟨56, true, (20741/62500)⟩, ⟨48, true, (5183/15625)⟩, ⟨37, false, (39101/62500)⟩, ⟨17, true, (55583/500000)⟩, ⟨678, true, (154221/1000000)⟩, ⟨367, true, (113773/1000000)⟩, ⟨67, true, (2279/15625)⟩, ⟨37, true, (399063/1000000)⟩, ⟨578, true, (167743/1000000)⟩, ⟨478, true, (145627/1000000)⟩, ⟨357, true, (157879/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨145, false, (136273327/251000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (57383409/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114726673/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 20, 21, 22, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 15, [37, 45, 36, 4, 1, 7, 28], ⟨168, true, (135463/1000000)⟩⟩, ⟨.polynomial 16, [41, 44, 1, 20, 38, 9, 24], ⟨346, true, (7943/62500)⟩⟩, ⟨.polynomial 17, [40, 45, 7, 21, 39, 47, 25], ⟨356, true, (45049/250000)⟩⟩, ⟨.polynomial 21, [37, 13, 48, 36, 11, 35, 28], ⟨178, true, (153231/1000000)⟩⟩, ⟨.polynomial 29, [6, 47, 3], ⟨18, true, (15651/40000)⟩⟩, ⟨.polynomial 31, [37, 20, 1], ⟨158, true, (206987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [34, 23, 52, 20, 25, 30], ⟨78, false, (615239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [34, 44, 9, 10, 52, 25, 1], ⟨568, true, (234819/1000000)⟩⟩]
def state44 : List Endpoint := [⟨568, true, (234819/1000000)⟩, ⟨78, false, (615239/1000000)⟩, ⟨158, true, (206987/500000)⟩, ⟨18, true, (15651/40000)⟩, ⟨178, true, (153231/1000000)⟩, ⟨356, true, (45049/250000)⟩, ⟨346, true, (7943/62500)⟩, ⟨168, true, (135463/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 20, 21, 11, 16, 47, 24], ⟨468, true, (3643/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [33, 1, 52, 16, 13, 4], ⟨16, true, (4071/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 21, 53, 23, 60, 16, 52], ⟨236, true, (129821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 43, 44, 46, 58, 18, 1], ⟨67, true, (72939/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [34, 44, 45, 47, 10, 9, 49], ⟨367, true, (4551/40000)⟩⟩, ⟨.polynomial 36, [16, 3, 50], ⟨13, true, (183251/500000)⟩⟩, ⟨.polynomial 37, [61, 57, 5], ⟨48, true, (8293/25000)⟩⟩, ⟨.polynomial 38, [61, 3, 45], ⟨56, true, (165939/500000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (165939/500000)⟩, ⟨48, true, (8293/25000)⟩, ⟨13, true, (183251/500000)⟩, ⟨367, true, (4551/40000)⟩, ⟨67, true, (72939/500000)⟩, ⟨236, true, (129821/1000000)⟩, ⟨16, true, (4071/25000)⟩, ⟨468, true, (3643/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨56, true, (165939/500000)⟩, ⟨48, true, (8293/25000)⟩, ⟨13, true, (183251/500000)⟩, ⟨367, true, (4551/40000)⟩, ⟨236, true, (129821/1000000)⟩, ⟨16, true, (4071/25000)⟩, ⟨168, true, (135463/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (69279/500000)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 5, 6, 15, 35, 36, 37, 40, 42, 45, 46, 47, 49, 53, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [5, 20, 6], ⟨18, true, (391303/1000000)⟩⟩, ⟨.polynomial 41, [5, 19, 4], ⟨237, true, (84149/250000)⟩⟩, ⟨.polynomial 1, [26, 23, 4, 11, 13], ⟨15, true, (34631/250000)⟩⟩, ⟨.polynomial 2, [27, 23, 10, 3, 13], ⟨36, true, (13833/125000)⟩⟩, ⟨.polynomial 45, [1, 24, 4, 3, 14], ⟨16, true, (81431/500000)⟩⟩, ⟨.polynomial 24, [1, 0, 21], ⟨13, true, (183263/500000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (183263/500000)⟩, ⟨16, true, (81431/500000)⟩, ⟨36, true, (13833/125000)⟩, ⟨15, true, (34631/250000)⟩, ⟨237, true, (84149/250000)⟩, ⟨18, true, (391303/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-183263/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-8293/25000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-84149/250000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-165939/500000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
def factor10 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor23 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (183263/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((183263/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (8293/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((8293/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (84149/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((84149/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (165939/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((165939/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123577/1000000),(458057/1000000)), ((12353/100000),(492047/1000000)), ((107987/200000),(875999/1000000)), ((113557/250000),(873569/1000000)), ((113557/250000),(875999/1000000)), ((108389/200000),(876407/1000000)), ((16577/62500),(276771/500000)), ((216577/1000000),(461053/1000000)), ((133949/500000),(353271/500000)), ((572969/1000000),(220/251)), ((147951/200000),1), ((123579/1000000),(65659/125000)), ((12353/100000),(129997/250000)), ((356343/500000),1)]

def box0 : Box := [((31/251),(229161/500000)), ((31/251),(492469/1000000)), ((266879/500000),(220/251)), ((454121/1000000),(220/251)), ((55807/125000),(220/251)), ((270839/500000),(220/251)), ((262361/1000000),(110777/200000)), ((43301/200000),(1197/2500)), ((51219/200000),(706941/1000000)), ((28639/50000),(220/251)), ((147887/200000),1), ((31/251),(133067/250000)), ((31/251),(260199/500000)), ((178091/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(229161/500000)⟩, ⟨0,5,true,(270839/500000)⟩, ⟨1,3,true,(454121/1000000)⟩, ⟨2,10,true,(147887/200000)⟩, ⟨3,13,true,(178091/250000)⟩, ⟨4,1,false,(492469/1000000)⟩, ⟨5,6,true,(262361/1000000)⟩, ⟨6,9,true,(28639/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(229161/500000)), ((31/251),(492469/1000000)), ((539589/1000000),(220/251)), ((227067/500000),(874009/1000000)), ((454121/1000000),(220/251)), ((270839/500000),(220/251)), ((132407/500000),(110777/200000)), ((43301/200000),(467547/1000000)), ((133013/500000),(706941/1000000)), ((28639/50000),(220/251)), ((147887/200000),1), ((31/251),(525369/1000000)), ((31/251),(260199/500000)), ((178091/250000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(467547/1000000)⟩, ⟨8,8,true,(133013/500000)⟩, ⟨9,4,true,(454121/1000000)⟩, ⟨10,2,true,(539589/1000000)⟩, ⟨1,3,true,(227067/500000)⟩, ⟨2,11,false,(525369/1000000)⟩, ⟨11,3,false,(874009/1000000)⟩, ⟨5,6,true,(132407/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(229161/500000)), ((123519/1000000),(492469/1000000)), ((539589/1000000),(219021/250000)), ((227067/500000),(874009/1000000)), ((227067/500000),(219021/250000)), ((270839/500000),(35057/40000)), ((132407/500000),(110777/200000)), ((43301/200000),(23087/50000)), ((53529/200000),(706941/1000000)), ((28639/50000),(220/251)), ((147887/200000),1), ((31/251),(525369/1000000)), ((123519/1000000),(260199/500000)), ((178091/250000),1)]
def cutGroup2 : List Cut := [⟨7,7,false,(23087/50000)⟩, ⟨8,8,true,(53529/200000)⟩, ⟨12,2,false,(219021/250000)⟩, ⟨13,4,false,(219021/250000)⟩, ⟨14,5,false,(35057/40000)⟩, ⟨15,12,true,(123519/1000000)⟩, ⟨16,1,true,(123519/1000000)⟩, ⟨9,4,true,(227067/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123577/1000000),(458057/1000000)), ((12353/100000),(492469/1000000)), ((107987/200000),(219021/250000)), ((113557/250000),(874009/1000000)), ((227067/500000),(219021/250000)), ((108389/200000),(35057/40000)), ((132407/500000),(110777/200000)), ((43301/200000),(23087/50000)), ((53529/200000),(706941/1000000)), ((28639/50000),(220/251)), ((147951/200000),1), ((31/251),(65659/125000)), ((123519/1000000),(260199/500000)), ((178091/250000),1)]
def cutGroup3 : List Cut := [⟨17,0,true,(123577/1000000)⟩, ⟨18,1,true,(12353/100000)⟩, ⟨10,2,true,(107987/200000)⟩, ⟨0,0,false,(458057/1000000)⟩, ⟨0,5,true,(108389/200000)⟩, ⟨1,3,true,(113557/250000)⟩, ⟨2,10,true,(147951/200000)⟩, ⟨2,11,false,(65659/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123577/1000000),(458057/1000000)), ((12353/100000),(492047/1000000)), ((107987/200000),(109509/125000)), ((113557/250000),(873569/1000000)), ((227067/500000),(219021/250000)), ((108389/200000),(35057/40000)), ((132407/500000),(276771/500000)), ((43301/200000),(23087/50000)), ((53529/200000),(706941/1000000)), ((28639/50000),(220/251)), ((147951/200000),1), ((123579/1000000),(65659/125000)), ((12353/100000),(129997/250000)), ((356343/500000),1)]
def cutGroup4 : List Cut := [⟨19,12,true,(12353/100000)⟩, ⟨20,11,true,(123579/1000000)⟩, ⟨21,2,false,(109509/125000)⟩, ⟨11,3,false,(873569/1000000)⟩, ⟨3,13,true,(356343/500000)⟩, ⟨22,12,false,(129997/250000)⟩, ⟨23,6,false,(276771/500000)⟩, ⟨4,1,false,(492047/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123577/1000000),(458057/1000000)), ((12353/100000),(492047/1000000)), ((107987/200000),(875999/1000000)), ((113557/250000),(873569/1000000)), ((227067/500000),(109509/125000)), ((108389/200000),(35057/40000)), ((16577/62500),(276771/500000)), ((216577/1000000),(461053/1000000)), ((133949/500000),(353271/500000)), ((572969/1000000),(220/251)), ((147951/200000),1), ((123579/1000000),(65659/125000)), ((12353/100000),(129997/250000)), ((356343/500000),1)]
def cutGroup5 : List Cut := [⟨5,6,true,(16577/62500)⟩, ⟨24,8,false,(353271/500000)⟩, ⟨6,9,true,(572969/1000000)⟩, ⟨7,7,false,(461053/1000000)⟩, ⟨8,8,true,(133949/500000)⟩, ⟨25,7,true,(216577/1000000)⟩, ⟨26,4,false,(109509/125000)⟩, ⟨12,2,false,(875999/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨13,4,false,(875999/1000000)⟩, ⟨14,5,false,(876407/1000000)⟩, ⟨9,4,true,(113557/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state46, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact coordinate_bounds p hbox hs hstate46


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAPR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpm
