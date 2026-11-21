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

/-! The scalar contradiction of the BC/FS route rpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmmm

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

def facts : List SFact := [Bracket.fact (7,2,8) true, Bracket.fact (8,0,7) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb14 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hc := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : 0 < Bracket.eval W (8,0,7) := lt_of_le_of_ne hn hc.symm
    exact p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 0
      ⟨Bracket.read_sound (b := (0,2,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (2,3,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (8,0,6)) (sg := true) ht14 (by decide)⟩ ⟨Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (2,3,7)) (sg := true) ht14 (by decide), Bracket.read_sound (b := (3,8,7)) (sg := true) ht14 (by decide), hp⟩
  let tb15 := (Bracket.fact (8,0,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,2,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,2,3,8⟩) ht15
      (by decide : Plucker.infer ⟨7,0,2,3,8⟩ tb15 = some (Bracket.fact (7,2,8) true))
  let tb16 := (Bracket.fact (7,2,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.quad (0,2,3,4) [6, 7] false
def clause : Clause := [(rel.index facts true).getD []]
end C1

namespace C2
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C2

namespace C3
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C3

namespace C4
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C4

namespace C5
def terms : SignedPoly := earSupportTerms (3,2,0,5,4) false (27556/15625)
def clause : Clause := [(terms.index facts).getD []]
end C5

namespace C6
def terms : SignedPoly := earSupportTerms (4,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C6

namespace C7
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,2,3,4) [6, 7] false (by decide +kernel),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C4.terms (by simpa [C4.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    ear_support_clause hs 3 2 0 5 4 false (66/125) (2/5) (2/5) (27556/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,5) false (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,0,5) false (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 0 5 true
              [(-1,[1]), (-1,[0, 4]), (1,[0, 1])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (0,5,4) false (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 50, 59, 57, 12], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [15], ⟨34, true, (310593/1000000)⟩⟩, ⟨.polynomial 2, [44, 16], ⟨37, true, (80399/500000)⟩⟩, ⟨.polynomial 3, [43, 17], ⟨39, true, (80399/500000)⟩⟩, ⟨.polynomial 4, [64], ⟨234, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,4, false⟩, [19, 48, 61, 63, 18, 16], ⟨46, false, (39199/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, false⟩, [20, 49, 62, 64, 18, 16], ⟨56, false, (648399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [21, 50, 63, 65, 5, 2], ⟨346, true, (63257/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (63257/500000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨39, true, (80399/500000)⟩, ⟨37, true, (80399/500000)⟩, ⟨34, true, (310593/1000000)⟩, ⟨13, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [22, 51, 64, 66, 4, 48], ⟨369, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [23, 52, 65, 67, 60, 48, 40], ⟨468, true, (132911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [21, 42, 62, 7, 24, 18], ⟨237, false, (112351/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [22, 43, 63, 8, 61, 41, 36], ⟨157, true, (67783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [22, 41, 61, 9, 63, 43, 36], ⟨478, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [7, 33, 58, 65, 61, 36, 30], ⟨579, true, (6029/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [23, 1, 58, 66, 70, 6, 40], ⟨367, true, (97139/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [8, 33, 60, 64, 13, 49, 7], ⟨347, true, (150771/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (150771/1000000)⟩, ⟨367, true, (97139/1000000)⟩, ⟨579, true, (6029/50000)⟩, ⟨478, true, (22547/200000)⟩, ⟨157, true, (67783/500000)⟩, ⟨237, false, (112351/200000)⟩, ⟨468, true, (132911/1000000)⟩, ⟨369, true, (94371/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [9, 34, 61, 65, 67, 40, 6], ⟨478, true, (62701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [24, 45, 55, 60, 22, 18], ⟨156, false, (2991/4000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [7, 3, 55, 61, 77, 17, 65], ⟨16, true, (93299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,9, true⟩, [25, 10, 55, 62, 23, 19], ⟨569, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [22, 42, 47, 4, 76, 73, 1], ⟨67, true, (56393/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 37, 39, 9, 55, 54, 13], ⟨347, true, (40369/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 37, 8, 40, 72, 3, 68], ⟨17, true, (46527/500000)⟩⟩, ⟨.polynomial 5, [18, 26], ⟨235, true, (93971/500000)⟩⟩]
def state2 : List Endpoint := [⟨235, true, (93971/500000)⟩, ⟨17, true, (46527/500000)⟩, ⟨347, true, (40369/250000)⟩, ⟨67, true, (56393/500000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨16, true, (93299/1000000)⟩, ⟨156, false, (2991/4000)⟩, ⟨478, true, (62701/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨235, true, (93971/500000)⟩, ⟨17, true, (46527/500000)⟩, ⟨347, true, (40369/250000)⟩, ⟨67, true, (56393/500000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨478, true, (62701/500000)⟩, ⟨367, true, (97139/1000000)⟩, ⟨579, true, (6029/50000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨37, true, (80399/500000)⟩, ⟨13, true, (11851/125000)⟩, ⟨134, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 7, 9, 10, 17, 18, 19, 21, 23, 26, 32, 33, 35, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 55, 58, 59, 60, 61, 65, 67, 68, 70, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 6, [41, 17], ⟨248, true, (4057/31250)⟩⟩, ⟨.polynomial 7, [12, 43, 3], ⟨34, true, (207637/500000)⟩⟩, ⟨.polynomial 8, [44, 5, 24], ⟨46, true, (149393/500000)⟩⟩, ⟨.polynomial 9, [45, 40, 8], ⟨48, true, (155701/500000)⟩⟩, ⟨.polynomial 10, [40, 38, 10], ⟨237, true, (283139/1000000)⟩⟩, ⟨.polynomial 11, [25, 12, 24], ⟨569, true, (15329/50000)⟩⟩, ⟨.polynomial 12, [4, 42, 51, 16, 24], ⟨346, true, (9311/62500)⟩⟩, ⟨.polynomial 13, [53, 43, 52, 7, 25], ⟨356, true, (131399/1000000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (131399/1000000)⟩, ⟨346, true, (9311/62500)⟩, ⟨569, true, (15329/50000)⟩, ⟨237, true, (283139/1000000)⟩, ⟨48, true, (155701/500000)⟩, ⟨46, true, (149393/500000)⟩, ⟨34, true, (207637/500000)⟩, ⟨248, true, (4057/31250)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 2, [3, 26], ⟨37, true, (163183/1000000)⟩⟩, ⟨.polynomial 14, [3, 17], ⟨59, true, (112263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [28, 46, 55, 57, 6, 9, 40], ⟨468, true, (73883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [27, 13, 53, 2, 29, 25], ⟨237, false, (54327/100000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [21, 34, 15, 54, 2, 37, 6], ⟨579, true, (63763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [28, 18, 50, 55, 58, 6, 40], ⟨367, true, (99913/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [22, 34, 17, 53, 12, 45, 7], ⟨347, true, (169007/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [23, 35, 18, 54, 11, 41, 4], ⟨478, true, (6609/50000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (6609/50000)⟩, ⟨347, true, (169007/1000000)⟩, ⟨367, true, (99913/1000000)⟩, ⟨579, true, (63763/500000)⟩, ⟨237, false, (54327/100000)⟩, ⟨468, true, (73883/500000)⟩, ⟨59, true, (112263/1000000)⟩, ⟨37, true, (163183/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 50, 52, 64, 28, 17], ⟨16, true, (46659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [30, 41, 45, 2, 62, 14, 0], ⟨67, true, (7181/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [22, 37, 5, 38, 58, 1, 56], ⟨17, true, (93061/1000000)⟩⟩, ⟨.polynomial 6, [15, 36], ⟨248, true, (72451/500000)⟩⟩, ⟨.polynomial 7, [11, 62, 5], ⟨34, true, (42519/100000)⟩⟩, ⟨.polynomial 8, [63, 3, 43], ⟨46, true, (9403/31250)⟩⟩, ⟨.polynomial 9, [64, 59, 6], ⟨48, true, (15909/50000)⟩⟩, ⟨.polynomial 10, [59, 57, 9], ⟨237, true, (285913/1000000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (285913/1000000)⟩, ⟨48, true, (15909/50000)⟩, ⟨46, true, (9403/31250)⟩, ⟨34, true, (42519/100000)⟩, ⟨248, true, (72451/500000)⟩, ⟨17, true, (93061/1000000)⟩, ⟨67, true, (7181/62500)⟩, ⟨16, true, (46659/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [44, 11, 43], ⟨569, true, (156763/500000)⟩⟩, ⟨.polynomial 15, [74, 68, 73, 4, 42], ⟨13, true, (1483/15625)⟩⟩, ⟨.polynomial 12, [5, 62, 71, 36, 44], ⟨346, true, (2361/15625)⟩⟩, ⟨.polynomial 2, [3, 45], ⟨37, true, (82391/500000)⟩⟩, ⟨.polynomial 14, [3, 36], ⟨59, true, (57403/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [47, 65, 74, 76, 6, 9, 59], ⟨468, true, (19057/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [46, 15, 72, 2, 48, 44], ⟨237, false, (541237/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [40, 53, 13, 73, 2, 56, 6], ⟨579, true, (128933/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (128933/1000000)⟩, ⟨237, false, (541237/1000000)⟩, ⟨468, true, (19057/125000)⟩, ⟨59, true, (57403/500000)⟩, ⟨37, true, (82391/500000)⟩, ⟨346, true, (2361/15625)⟩, ⟨13, true, (1483/15625)⟩, ⟨569, true, (156763/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [47, 16, 69, 74, 77, 5, 59], ⟨367, true, (6261/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [41, 53, 15, 72, 12, 64, 6], ⟨347, true, (85367/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [42, 54, 16, 73, 11, 60, 4], ⟨478, true, (5353/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 69, 71, 83, 9, 16], ⟨16, true, (93339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [49, 60, 64, 2, 81, 14, 0], ⟨67, true, (28781/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [41, 56, 5, 57, 77, 1, 75], ⟨17, true, (46533/500000)⟩⟩, ⟨.polynomial 6, [15, 55], ⟨248, true, (18507/125000)⟩⟩, ⟨.polynomial 7, [11, 81, 5], ⟨34, true, (107129/250000)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (107129/250000)⟩, ⟨248, true, (18507/125000)⟩, ⟨17, true, (46533/500000)⟩, ⟨67, true, (28781/250000)⟩, ⟨16, true, (93339/1000000)⟩, ⟨478, true, (5353/40000)⟩, ⟨347, true, (85367/500000)⟩, ⟨367, true, (6261/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨34, true, (107129/250000)⟩, ⟨248, true, (18507/125000)⟩, ⟨17, true, (46533/500000)⟩, ⟨67, true, (28781/250000)⟩, ⟨478, true, (5353/40000)⟩, ⟨347, true, (85367/500000)⟩, ⟨367, true, (6261/62500)⟩, ⟨579, true, (128933/1000000)⟩, ⟨356, true, (131399/1000000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨134, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 32, 44, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [41, 3, 22], ⟨46, true, (75281/250000)⟩⟩, ⟨.polynomial 9, [42, 38, 5], ⟨48, true, (12793/40000)⟩⟩, ⟨.polynomial 10, [38, 36, 8], ⟨237, true, (8943/31250)⟩⟩, ⟨.polynomial 11, [23, 10, 22], ⟨569, true, (314933/1000000)⟩⟩, ⟨.polynomial 15, [51, 46, 50, 4, 21], ⟨13, true, (298/3125)⟩⟩, ⟨.polynomial 12, [5, 41, 49, 17, 23], ⟨346, true, (75909/500000)⟩⟩, ⟨.polynomial 2, [3, 24], ⟨37, true, (82467/500000)⟩⟩, ⟨.polynomial 14, [3, 17], ⟨59, true, (115321/1000000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (115321/1000000)⟩, ⟨37, true, (82467/500000)⟩, ⟨346, true, (75909/500000)⟩, ⟨13, true, (298/3125)⟩, ⟨569, true, (314933/1000000)⟩, ⟨237, true, (8943/31250)⟩, ⟨48, true, (12793/40000)⟩, ⟨46, true, (75281/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [26, 44, 52, 53, 6, 9, 38], ⟨468, true, (30697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [25, 14, 50, 2, 27, 23], ⟨237, false, (54077/100000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [21, 32, 13, 51, 2, 35, 6], ⟨579, true, (64609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [26, 15, 48, 52, 55, 5, 38], ⟨367, true, (12533/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [22, 32, 15, 51, 12, 43, 6], ⟨347, true, (85657/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [23, 33, 16, 52, 11, 39, 4], ⟨478, true, (2097/15625)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 48, 50, 60, 9, 16], ⟨16, true, (93417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [28, 39, 43, 2, 59, 14, 0], ⟨67, true, (28791/250000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (28791/250000)⟩, ⟨16, true, (93417/1000000)⟩, ⟨478, true, (2097/15625)⟩, ⟨347, true, (85657/500000)⟩, ⟨367, true, (12533/125000)⟩, ⟨579, true, (64609/500000)⟩, ⟨237, false, (54077/100000)⟩, ⟨468, true, (30697/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [25, 35, 5, 36, 56, 1, 54], ⟨17, true, (93081/1000000)⟩⟩, ⟨.polynomial 6, [15, 34], ⟨248, true, (148821/1000000)⟩⟩, ⟨.polynomial 7, [11, 59, 5], ⟨34, true, (6707/15625)⟩⟩, ⟨.polynomial 8, [60, 3, 41], ⟨46, true, (75291/250000)⟩⟩, ⟨.polynomial 9, [61, 57, 6], ⟨48, true, (20013/62500)⟩⟩, ⟨.polynomial 10, [57, 55, 9], ⟨237, true, (35783/125000)⟩⟩, ⟨.polynomial 11, [42, 11, 41], ⟨569, true, (157609/500000)⟩⟩, ⟨.polynomial 15, [70, 65, 69, 4, 40], ⟨13, true, (95459/1000000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (95459/1000000)⟩, ⟨569, true, (157609/500000)⟩, ⟨237, true, (35783/125000)⟩, ⟨48, true, (20013/62500)⟩, ⟨46, true, (75291/250000)⟩, ⟨34, true, (6707/15625)⟩, ⟨248, true, (148821/1000000)⟩, ⟨17, true, (93081/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [5, 60, 68, 36, 42], ⟨346, true, (6079/40000)⟩⟩, ⟨.polynomial 2, [3, 43], ⟨37, true, (20623/125000)⟩⟩, ⟨.polynomial 14, [3, 36], ⟨59, true, (57713/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [45, 63, 71, 72, 6, 9, 57], ⟨468, true, (38433/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [44, 15, 69, 2, 46, 42], ⟨237, false, (270307/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [40, 51, 13, 70, 2, 54, 6], ⟨579, true, (32319/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [45, 16, 67, 71, 74, 5, 57], ⟨367, true, (100283/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [41, 51, 15, 70, 12, 62, 6], ⟨347, true, (171441/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (171441/1000000)⟩, ⟨367, true, (100283/1000000)⟩, ⟨579, true, (32319/250000)⟩, ⟨237, false, (270307/500000)⟩, ⟨468, true, (38433/250000)⟩, ⟨59, true, (57713/500000)⟩, ⟨37, true, (20623/125000)⟩, ⟨346, true, (6079/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [42, 52, 16, 71, 11, 58, 4], ⟨478, true, (134299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 67, 69, 79, 9, 16], ⟨16, true, (23359/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [47, 58, 62, 2, 78, 14, 0], ⟨67, true, (28793/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [44, 54, 5, 55, 75, 1, 73], ⟨17, true, (18617/200000)⟩⟩, ⟨.polynomial 6, [15, 53], ⟨248, true, (148999/1000000)⟩⟩, ⟨.polynomial 7, [11, 78, 5], ⟨34, true, (17177/40000)⟩⟩, ⟨.polynomial 8, [79, 3, 60], ⟨46, true, (75293/250000)⟩⟩, ⟨.polynomial 9, [80, 76, 6], ⟨48, true, (320299/1000000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (320299/1000000)⟩, ⟨46, true, (75293/250000)⟩, ⟨34, true, (17177/40000)⟩, ⟨248, true, (148999/1000000)⟩, ⟨17, true, (18617/200000)⟩, ⟨67, true, (28793/250000)⟩, ⟨16, true, (23359/250000)⟩, ⟨478, true, (134299/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (320299/1000000)⟩, ⟨46, true, (75293/250000)⟩, ⟨34, true, (17177/40000)⟩, ⟨248, true, (148999/1000000)⟩, ⟨17, true, (18617/200000)⟩, ⟨67, true, (28793/250000)⟩, ⟨478, true, (134299/1000000)⟩, ⟨347, true, (171441/1000000)⟩, ⟨367, true, (100283/1000000)⟩, ⟨579, true, (32319/250000)⟩, ⟨356, true, (131399/1000000)⟩, ⟨569, false, (659989/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨134, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [38, 36, 8], ⟨237, true, (286283/1000000)⟩⟩, ⟨.polynomial 11, [23, 10, 22], ⟨569, true, (78819/250000)⟩⟩, ⟨.polynomial 15, [51, 46, 50, 4, 21], ⟨13, true, (95483/1000000)⟩⟩, ⟨.polynomial 12, [5, 41, 49, 17, 23], ⟨346, true, (152013/1000000)⟩⟩, ⟨.polynomial 2, [3, 24], ⟨37, true, (32999/200000)⟩⟩, ⟨.polynomial 14, [3, 17], ⟨59, true, (115447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [26, 44, 52, 53, 6, 9, 38], ⟨468, true, (153789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [25, 14, 50, 2, 27, 23], ⟨237, false, (27029/50000)⟩⟩]
def state13 : List Endpoint := [⟨237, false, (27029/50000)⟩, ⟨468, true, (153789/1000000)⟩, ⟨59, true, (115447/1000000)⟩, ⟨37, true, (32999/200000)⟩, ⟨346, true, (152013/1000000)⟩, ⟨13, true, (95483/1000000)⟩, ⟨569, true, (78819/250000)⟩, ⟨237, true, (286283/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [21, 32, 13, 51, 2, 35, 6], ⟨579, true, (129287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [26, 15, 48, 52, 55, 5, 38], ⟨367, true, (1567/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [22, 32, 15, 51, 12, 43, 6], ⟨347, true, (10717/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [23, 33, 16, 52, 11, 39, 4], ⟨478, true, (1679/12500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 48, 50, 60, 9, 16], ⟨16, true, (93441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [28, 39, 43, 2, 59, 14, 0], ⟨67, true, (57587/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [25, 35, 5, 36, 56, 1, 54], ⟨17, true, (46543/500000)⟩⟩, ⟨.polynomial 6, [15, 34], ⟨248, true, (74521/500000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (74521/500000)⟩, ⟨17, true, (46543/500000)⟩, ⟨67, true, (57587/500000)⟩, ⟨16, true, (93441/1000000)⟩, ⟨478, true, (1679/12500)⟩, ⟨347, true, (10717/62500)⟩, ⟨367, true, (1567/15625)⟩, ⟨579, true, (129287/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [11, 59, 5], ⟨34, true, (429467/1000000)⟩⟩, ⟨.polynomial 9, [60, 56, 5], ⟨48, true, (1001/3125)⟩⟩, ⟨.polynomial 10, [56, 54, 8], ⟨237, true, (17893/62500)⟩⟩, ⟨.polynomial 11, [41, 10, 40], ⟨569, true, (315287/1000000)⟩⟩, ⟨.polynomial 15, [69, 64, 68, 3, 39], ⟨13, true, (95489/1000000)⟩⟩, ⟨.polynomial 12, [4, 59, 67, 35, 41], ⟨346, true, (76011/500000)⟩⟩, ⟨.polynomial 2, [3, 42], ⟨37, true, (82499/500000)⟩⟩, ⟨.polynomial 14, [3, 35], ⟨59, true, (115451/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (115451/1000000)⟩, ⟨37, true, (82499/500000)⟩, ⟨346, true, (76011/500000)⟩, ⟨13, true, (95489/1000000)⟩, ⟨569, true, (315287/1000000)⟩, ⟨237, true, (17893/62500)⟩, ⟨48, true, (1001/3125)⟩, ⟨34, true, (429467/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [44, 62, 70, 71, 6, 8, 56], ⟨468, true, (153803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,3, true⟩, [43, 14, 68, 2, 45, 41], ⟨237, false, (540571/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [39, 50, 12, 69, 2, 53, 6], ⟨579, true, (12929/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [44, 15, 66, 70, 73, 5, 56], ⟨367, true, (100289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [40, 50, 14, 69, 11, 61, 6], ⟨347, true, (4287/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [41, 51, 15, 70, 11, 57, 4], ⟨478, true, (5373/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 2, 66, 68, 78, 9, 15], ⟨16, true, (93443/1000000)⟩⟩, ⟨.polynomial 6, [13, 50], ⟨248, true, (149051/1000000)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (149051/1000000)⟩, ⟨16, true, (93443/1000000)⟩, ⟨478, true, (5373/40000)⟩, ⟨347, true, (4287/25000)⟩, ⟨367, true, (100289/1000000)⟩, ⟨579, true, (12929/100000)⟩, ⟨237, false, (540571/1000000)⟩, ⟨468, true, (153803/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨248, true, (149051/1000000)⟩, ⟨16, true, (93443/1000000)⟩, ⟨478, true, (5373/40000)⟩, ⟨347, true, (4287/25000)⟩, ⟨367, true, (100289/1000000)⟩, ⟨579, true, (12929/100000)⟩, ⟨37, true, (82499/500000)⟩, ⟨17, true, (46543/500000)⟩, ⟨67, true, (57587/500000)⟩, ⟨356, true, (131399/1000000)⟩, ⟨56, false, (648399/1000000)⟩, ⟨46, false, (39199/62500)⟩, ⟨234, true, (279/1000)⟩, ⟨48, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 9, 17, 18, 42, 44, 45, 46, 49, 51, 52, 53, 54, 55, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [6, 34, 3], ⟨34, true, (214739/500000)⟩⟩, ⟨.polynomial 9, [35, 32, 3], ⟨48, true, (12813/40000)⟩⟩, ⟨.polynomial 10, [32, 30, 6], ⟨237, true, (286289/1000000)⟩⟩, ⟨.polynomial 11, [20, 8, 19], ⟨569, true, (31529/100000)⟩⟩, ⟨.polynomial 12, [3, 34, 40, 16, 19], ⟨346, true, (19003/125000)⟩⟩, ⟨.polynomial 2, [2, 20], ⟨37, true, (164999/1000000)⟩⟩, ⟨.polynomial 14, [2, 16], ⟨59, true, (28863/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [22, 37, 43, 44, 5, 7, 31], ⟨468, true, (76903/500000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (76903/500000)⟩, ⟨59, true, (28863/250000)⟩, ⟨37, true, (164999/1000000)⟩, ⟨346, true, (19003/125000)⟩, ⟨569, true, (31529/100000)⟩, ⟨237, true, (286289/1000000)⟩, ⟨48, true, (12813/40000)⟩, ⟨34, true, (214739/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [18, 25, 16, 41, 7, 33, 3], ⟨347, true, (171481/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [19, 26, 17, 42, 7, 30, 1], ⟨478, true, (67163/500000)⟩⟩, ⟨.polynomial 6, [8, 24], ⟨248, true, (74527/500000)⟩⟩, ⟨.polynomial 7, [5, 45, 2], ⟨34, true, (10737/25000)⟩⟩, ⟨.polynomial 9, [46, 43, 2], ⟨48, true, (160163/500000)⟩⟩, ⟨.polynomial 12, [1, 43, 49, 25, 28], ⟨346, true, (6081/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,8, true⟩, [29, 44, 50, 51, 1, 3, 38], ⟨468, true, (153807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,6, true⟩, [28, 5, 46, 49, 51, 1, 37], ⟨367, true, (10029/100000)⟩⟩]
def state18 : List Endpoint := [⟨367, true, (10029/100000)⟩, ⟨468, true, (153807/1000000)⟩, ⟨346, true, (6081/40000)⟩, ⟨48, true, (160163/500000)⟩, ⟨34, true, (10737/25000)⟩, ⟨248, true, (74527/500000)⟩, ⟨478, true, (67163/500000)⟩, ⟨347, true, (171481/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [26, 33, 24, 49, 4, 41, 2], ⟨347, true, (85741/500000)⟩⟩, ⟨.polynomial 7, [11, 51, 0], ⟨34, true, (429481/1000000)⟩⟩, ⟨.polynomial 10, [48, 46, 2], ⟨237, true, (28629/100000)⟩⟩, ⟨.polynomial 16, [28, 53, 36, 1, 3, 54, 30], ⟨357, true, (5443/50000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (5443/50000)⟩, ⟨237, true, (28629/100000)⟩, ⟨34, true, (429481/1000000)⟩, ⟨347, true, (85741/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-160163/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-28863/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-153807/1000000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-31529/100000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93443/1000000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-28629/100000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-12929/100000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-46543/500000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-5443/50000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (160163/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((160163/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (28863/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((28863/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨468, true, (153807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((153807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (31529/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((31529/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (28629/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((28629/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (12929/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((12929/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (46543/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((46543/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (5443/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((5443/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((442753/1000000),(114529/200000)), ((223491/1000000),(357463/1000000)), ((361901/500000),(870469/1000000)), ((526753/1000000),(214719/250000)), ((667567/1000000),(870469/1000000)), ((702919/1000000),(214719/250000)), ((76663/200000),(123529/250000)), ((2204/15625),(42793/200000)), ((386453/1000000),(123641/200000)), ((217113/500000),(328931/500000)), ((42663/50000),1), ((2204/15625),(522313/1000000)), ((223491/1000000),(50411/100000)), ((53221/62500),1)]

def box0 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(556169/1000000)), ((45951/250000),(31657/55000)), ((295471/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,11,false,(556169/1000000)⟩, ⟨3,13,true,(295471/500000)⟩, ⟨4,12,true,(45951/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(865741/1000000)), ((31/251),(410749/500000)), ((134607/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(556169/1000000)), ((45951/250000),(31657/55000)), ((159247/200000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(134259/1000000)⟩, ⟨6,2,false,(874703/1000000)⟩, ⟨6,10,true,(387173/500000)⟩, ⟨7,13,true,(297647/500000)⟩, ⟨8,5,false,(865741/1000000)⟩, ⟨8,13,true,(159247/200000)⟩, ⟨9,7,true,(134607/1000000)⟩, ⟨10,6,false,(410749/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((231973/500000),(220/251)), ((151977/250000),(865741/1000000)), ((69201/250000),(631281/1000000)), ((134607/1000000),(544833/1000000)), ((31/251),(220/251)), ((414373/1000000),(838557/1000000)), ((387173/500000),1), ((134259/1000000),(556169/1000000)), ((45951/250000),(512163/1000000)), ((159247/200000),1)]
def cutGroup2 : List Cut := [⟨11,4,true,(231973/500000)⟩, ⟨11,7,false,(544833/1000000)⟩, ⟨11,12,false,(512163/1000000)⟩, ⟨12,6,true,(18869/100000)⟩, ⟨13,6,false,(631281/1000000)⟩, ⟨14,6,true,(69201/250000)⟩, ⟨15,9,true,(414373/1000000)⟩, ⟨16,9,false,(838557/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((372949/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((231973/500000),(220/251)), ((151977/250000),(865741/1000000)), ((309637/1000000),(631281/1000000)), ((134607/1000000),(544833/1000000)), ((147871/500000),(723283/1000000)), ((414373/1000000),(780519/1000000)), ((387173/500000),1), ((134259/1000000),(556169/1000000)), ((45951/250000),(512163/1000000)), ((159247/200000),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(187969/1000000)⟩, ⟨18,8,false,(153469/200000)⟩, ⟨19,8,true,(69201/250000)⟩, ⟨20,6,true,(309637/1000000)⟩, ⟨21,8,false,(723283/1000000)⟩, ⟨22,8,true,(147871/500000)⟩, ⟨23,9,false,(780519/1000000)⟩, ⟨24,0,true,(372949/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((372949/1000000),(31657/55000)), ((45951/250000),(48971/125000)), ((615049/1000000),(872801/1000000)), ((23343/55000),(865741/1000000)), ((231973/500000),(874703/1000000)), ((151977/250000),(865741/1000000)), ((309637/1000000),(63571/125000)), ((134607/1000000),(26551/100000)), ((147871/500000),(723283/1000000)), ((414373/1000000),(700227/1000000)), ((387173/500000),1), ((134607/1000000),(556169/1000000)), ((45951/250000),(512163/1000000)), ((159247/200000),1)]
def cutGroup4 : List Cut := [⟨24,2,true,(615049/1000000)⟩, ⟨24,6,false,(63571/125000)⟩, ⟨24,7,false,(26551/100000)⟩, ⟨25,9,false,(700227/1000000)⟩, ⟨26,3,false,(865741/1000000)⟩, ⟨27,4,false,(874703/1000000)⟩, ⟨28,11,true,(134607/1000000)⟩, ⟨29,2,false,(872801/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((372949/1000000),(31657/55000)), ((47249/250000),(48971/125000)), ((615049/1000000),(872801/1000000)), ((45869/100000),(432511/500000)), ((231973/500000),(872801/1000000)), ((305167/500000),(432511/500000)), ((309637/1000000),(63571/125000)), ((134607/1000000),(26551/100000)), ((147871/500000),(723283/1000000)), ((414373/1000000),(700227/1000000)), ((387173/500000),1), ((134607/1000000),(556169/1000000)), ((47249/250000),(512163/1000000)), ((159247/200000),1)]
def cutGroup5 : List Cut := [⟨30,4,false,(872801/1000000)⟩, ⟨31,3,false,(432511/500000)⟩, ⟨32,5,false,(432511/500000)⟩, ⟨33,12,true,(47249/250000)⟩, ⟨34,1,true,(47249/250000)⟩, ⟨34,5,true,(305167/500000)⟩, ⟨35,3,true,(456949/1000000)⟩, ⟨36,3,true,(45869/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((408011/1000000),(573787/1000000)), ((25437/125000),(193279/500000)), ((675239/1000000),(872801/1000000)), ((45869/100000),(432511/500000)), ((593253/1000000),(872801/1000000)), ((129719/200000),(432511/500000)), ((309637/1000000),(63571/125000)), ((134607/1000000),(26551/100000)), ((147871/500000),(723283/1000000)), ((414373/1000000),(700227/1000000)), ((387173/500000),1), ((134607/1000000),(68087/125000)), ((47249/250000),(512163/1000000)), ((159247/200000),1)]
def cutGroup6 : List Cut := [⟨37,0,false,(573787/1000000)⟩, ⟨37,4,true,(593253/1000000)⟩, ⟨0,0,true,(408011/1000000)⟩, ⟨0,1,false,(193279/500000)⟩, ⟨0,2,true,(675239/1000000)⟩, ⟨1,1,true,(25437/125000)⟩, ⟨1,5,true,(129719/200000)⟩, ⟨2,11,false,(68087/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((408011/1000000),(573787/1000000)), ((25437/125000),(193279/500000)), ((675239/1000000),(435957/500000)), ((45869/100000),(432511/500000)), ((593253/1000000),(872801/1000000)), ((129719/200000),(17221/20000)), ((309637/1000000),(63571/125000)), ((69567/500000),(26551/100000)), ((147871/500000),(723283/1000000)), ((414373/1000000),(700227/1000000)), ((834917/1000000),1), ((2779/20000),(68087/125000)), ((25437/125000),(253277/500000)), ((837079/1000000),1)]
def cutGroup7 : List Cut := [⟨4,12,true,(25437/125000)⟩, ⟨5,11,true,(2779/20000)⟩, ⟨6,2,false,(435957/500000)⟩, ⟨6,10,true,(834917/1000000)⟩, ⟨8,5,false,(17221/20000)⟩, ⟨8,13,true,(837079/1000000)⟩, ⟨9,7,true,(69567/500000)⟩, ⟨11,12,false,(253277/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((414431/1000000),(573787/1000000)), ((25437/125000),(193279/500000)), ((341161/500000),(435957/500000)), ((45869/100000),(432511/500000)), ((593253/1000000),(872801/1000000)), ((129719/200000),(17221/20000)), ((354789/1000000),(498409/1000000)), ((69567/500000),(26551/100000)), ((36421/100000),(637937/1000000)), ((428309/1000000),(700227/1000000)), ((834917/1000000),1), ((2779/20000),(68087/125000)), ((25437/125000),(253277/500000)), ((837079/1000000),1)]
def cutGroup8 : List Cut := [⟨15,9,true,(428309/1000000)⟩, ⟨19,8,true,(18531/62500)⟩, ⟨20,6,true,(354789/1000000)⟩, ⟨21,8,false,(637937/1000000)⟩, ⟨22,8,true,(36421/100000)⟩, ⟨24,0,true,(414431/1000000)⟩, ⟨24,2,true,(341161/500000)⟩, ⟨24,6,false,(498409/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((414431/1000000),(573787/1000000)), ((25437/125000),(193279/500000)), ((341161/500000),(871177/1000000)), ((45869/100000),(107589/125000)), ((593253/1000000),(871177/1000000)), ((129719/200000),(17221/20000)), ((354789/1000000),(498409/1000000)), ((69567/500000),(233647/1000000)), ((36421/100000),(637937/1000000)), ((428309/1000000),(666577/1000000)), ((834917/1000000),1), ((69567/500000),(68087/125000)), ((25437/125000),(253277/500000)), ((837079/1000000),1)]
def cutGroup9 : List Cut := [⟨24,7,false,(233647/1000000)⟩, ⟨25,9,false,(666577/1000000)⟩, ⟨26,3,false,(17221/20000)⟩, ⟨27,4,false,(435957/500000)⟩, ⟨28,11,true,(69567/500000)⟩, ⟨29,2,false,(871177/1000000)⟩, ⟨30,4,false,(871177/1000000)⟩, ⟨31,3,false,(107589/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((105237/250000),(8953/15625)), ((52097/250000),(193279/500000)), ((341161/500000),(871177/1000000)), ((498431/1000000),(107589/125000)), ((635279/1000000),(871177/1000000)), ((131003/200000),(107589/125000)), ((354789/1000000),(498409/1000000)), ((69567/500000),(233647/1000000)), ((36421/100000),(637937/1000000)), ((428309/1000000),(666577/1000000)), ((834917/1000000),1), ((69567/500000),(68087/125000)), ((52097/250000),(253277/500000)), ((837079/1000000),1)]
def cutGroup10 : List Cut := [⟨32,5,false,(107589/125000)⟩, ⟨33,12,true,(52097/250000)⟩, ⟨34,1,true,(52097/250000)⟩, ⟨34,5,true,(131003/200000)⟩, ⟨35,3,true,(498431/1000000)⟩, ⟨37,0,false,(8953/15625)⟩, ⟨37,4,true,(635279/1000000)⟩, ⟨0,0,true,(105237/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((105237/250000),(8953/15625)), ((211477/1000000),(19213/50000)), ((139061/200000),(870787/1000000)), ((498431/1000000),(107589/125000)), ((635279/1000000),(871177/1000000)), ((662971/1000000),(107589/125000)), ((354789/1000000),(498409/1000000)), ((69567/500000),(233647/1000000)), ((36421/100000),(637937/1000000)), ((428309/1000000),(666577/1000000)), ((834917/1000000),1), ((140973/1000000),(270193/500000)), ((211477/1000000),(253277/500000)), ((837079/1000000),1)]
def cutGroup11 : List Cut := [⟨0,1,false,(19213/50000)⟩, ⟨0,2,true,(139061/200000)⟩, ⟨1,1,true,(211477/1000000)⟩, ⟨1,5,true,(662971/1000000)⟩, ⟨2,11,false,(270193/500000)⟩, ⟨4,12,true,(211477/1000000)⟩, ⟨5,11,true,(140973/1000000)⟩, ⟨6,2,false,(870787/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((105237/250000),(8953/15625)), ((211477/1000000),(357463/1000000)), ((139061/200000),(870787/1000000)), ((498431/1000000),(107589/125000)), ((635279/1000000),(871177/1000000)), ((662971/1000000),(859027/1000000)), ((76663/200000),(498409/1000000)), ((2204/15625),(233647/1000000)), ((36421/100000),(637937/1000000)), ((217113/500000),(666577/1000000)), ((42663/50000),1), ((140973/1000000),(270193/500000)), ((211477/1000000),(50411/100000)), ((53221/62500),1)]
def cutGroup12 : List Cut := [⟨6,10,true,(42663/50000)⟩, ⟨8,5,false,(859027/1000000)⟩, ⟨8,13,true,(53221/62500)⟩, ⟨9,7,true,(2204/15625)⟩, ⟨11,12,false,(50411/100000)⟩, ⟨15,9,true,(217113/500000)⟩, ⟨20,1,false,(357463/1000000)⟩, ⟨20,6,true,(76663/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((442753/1000000),(8953/15625)), ((211477/1000000),(357463/1000000)), ((361901/500000),(870787/1000000)), ((498431/1000000),(859027/1000000)), ((635279/1000000),(871177/1000000)), ((662971/1000000),(859027/1000000)), ((76663/200000),(123529/250000)), ((2204/15625),(42793/200000)), ((386453/1000000),(123641/200000)), ((217113/500000),(328931/500000)), ((42663/50000),1), ((140973/1000000),(270193/500000)), ((211477/1000000),(50411/100000)), ((53221/62500),1)]
def cutGroup13 : List Cut := [⟨21,8,false,(123641/200000)⟩, ⟨22,8,true,(386453/1000000)⟩, ⟨24,0,true,(442753/1000000)⟩, ⟨24,2,true,(361901/500000)⟩, ⟨24,6,false,(123529/250000)⟩, ⟨24,7,false,(42793/200000)⟩, ⟨25,9,false,(328931/500000)⟩, ⟨26,3,false,(859027/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((442753/1000000),(8953/15625)), ((211477/1000000),(357463/1000000)), ((361901/500000),(870469/1000000)), ((498431/1000000),(214719/250000)), ((635279/1000000),(870469/1000000)), ((662971/1000000),(214719/250000)), ((76663/200000),(123529/250000)), ((2204/15625),(42793/200000)), ((386453/1000000),(123641/200000)), ((217113/500000),(328931/500000)), ((42663/50000),1), ((2204/15625),(522313/1000000)), ((223491/1000000),(50411/100000)), ((53221/62500),1)]
def cutGroup14 : List Cut := [⟨27,4,false,(870787/1000000)⟩, ⟨28,11,true,(2204/15625)⟩, ⟨29,2,false,(870469/1000000)⟩, ⟨29,11,false,(522313/1000000)⟩, ⟨30,4,false,(870469/1000000)⟩, ⟨31,3,false,(214719/250000)⟩, ⟨32,5,false,(214719/250000)⟩, ⟨33,12,true,(223491/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨34,1,true,(223491/1000000)⟩, ⟨34,5,true,(702919/1000000)⟩, ⟨35,3,true,(526753/1000000)⟩, ⟨37,0,false,(114529/200000)⟩, ⟨37,4,true,(667567/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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
  exact coordinate_bounds p hs hstate19

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (5,2,7) false, Bracket.fact (8,0,7) false, Bracket.fact (2,4,6) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-50405464837/500000000000))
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
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-13049323/50000000))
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
            [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((-11535583507/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-37412971109/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-49536818709/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((182998443/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((8391332879/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-10974834403/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((52518259561/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-8412227539/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-88536854581/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-50238445093/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-31527844789/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-5548301751/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-32999473643/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5444513583/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-34894847983/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-209248801099/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    apply Bracket.fact_intro (2,4,6) false
    change sarea (W 2) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,4,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,2,4)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
          [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((674961991953/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (2,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (0,2,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
          [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((140349062747/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (8,0,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((323489/500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((323489/500000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (3,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨169, false, (53948983323/125000000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨139, false, (612948298079/1000000000000)⟩, ⟨137, false, (401935693681/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨349, false, (176475777609/250000000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨278, false, (243924497943/500000000000)⟩, ⟨269, false, (433/1600)⟩, ⟨129, false, (120853647193/250000000000)⟩, ⟨126, false, (56050513863/200000000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨239, false, (323489/500000)⟩, ⟨237, false, (106405560259/250000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨46, false, (143255079199/250000000000)⟩, ⟨35, false, (870469/1000000)⟩, ⟨34, false, (821800212339/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨28, false, (140349062747/250000000000)⟩, ⟨25, false, (65123332087/100000000000)⟩, ⟨24, false, (674961991953/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨689, true, (209248801099/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (440285158433/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (154928340357/1000000000000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (8706147129/40000000000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (175555889289/1000000000000)⟩, ⟨134, true, (274785979073/500000000000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨128, true, (398927432371/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (133910114461/250000000000)⟩, ⟨249, true, (21010422179/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨239, true, (19496927919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (31151910459/125000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (37412971109/200000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨34, true, (31472023/62500000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (105026745307/250000000000)⟩, ⟨24, true, (115381561/250000000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (53948983323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((53948983323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (786165323747/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((786165323747/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (612948298079/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((612948298079/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (401935693681/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((401935693681/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (323489/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((323489/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (870469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((870469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (176475777609/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((176475777609/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (214719/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((214719/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (776509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((776509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (243924497943/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((243924497943/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (433/1600) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((433/1600))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (120853647193/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((120853647193/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (56050513863/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((56050513863/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (323489/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((323489/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (11154209621/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((11154209621/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (99758942657/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((99758942657/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (27869684519/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((27869684519/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (323489/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((323489/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (106405560259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((106405560259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (69459234591/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((69459234591/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (323489/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((323489/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (69459234591/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((69459234591/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (42873127397/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((42873127397/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (51403258067/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((51403258067/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (180263274783/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((180263274783/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (586847788421/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((586847788421/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (362222171687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((362222171687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) false (143255079199/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
              [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((143255079199/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (870469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((870469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (821800212339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((821800212339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (88287934263/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((88287934263/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (140349062747/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((140349062747/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (65123332087/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((65123332087/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (674961991953/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((674961991953/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (37048871681/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((37048871681/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (6,8,9) true (209248801099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
              [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-209248801099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (440285158433/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-440285158433/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (154928340357/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-154928340357/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (35281/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-35281/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (8706147129/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-8706147129/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (33775155407/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33775155407/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (175555889289/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-175555889289/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (274785979073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-274785979073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (129531/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-129531/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (1479119357/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-1479119357/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (398927432371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-398927432371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (133910114461/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-133910114461/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (21010422179/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-21010422179/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (319973086571/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-319973086571/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (25241057343/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-25241057343/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (19496927919/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-19496927919/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (31151910459/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-31151910459/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (37412971109/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-37412971109/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (178199787661/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-178199787661/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (329842867277/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-329842867277/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (27663972337/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-27663972337/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (31472023/62500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-31472023/62500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (11894414511/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-11894414511/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (105026745307/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-105026745307/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (115381561/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-115381561/250000000))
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [[(-1,[23, 246]), (-1,[24, 236]), (1,[26, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [[(-1,[24, 268]), (1,[26, 248]), (-1,[28, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(1,[23, 356]), (-1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(1,[23, 367]), (-1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(1,[23, 369]), (-1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨3,0,2,7,9⟩
def clause : Clause := [[(-1,[23, 379]), (1,[37, 239]), (-1,[39, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(1,[35, 136]), (-1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (-1,[36, 358]), (1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [[(-1,[345, 368]), (1,[346, 358]), (-1,[348, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,0,2,3,1⟩
def clause : Clause := [[(1,[26, 136]), (-1,[36, 126]), (-1,[16, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(1,[26, 369]), (-1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(-1,[236, 456]), (-1,[246, 356]), (1,[256, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(-1,[246, 38]), (1,[468, 23]), (-1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (1,[568, 23]), (-1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 3 2 6 7 8
def clause : Clause := [[(-1,[267, 38]), (1,[678, 23]), (-1,[278, 36]), (-1,[268, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 3 2 6 8 9
def clause : Clause := [[(-1,[268, 39]), (1,[689, 23]), (-1,[289, 36]), (-1,[269, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (1,[357, 24]), (-1,[257, 34]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 4 2 5 1 9
def clause : Clause := [[(1,[125, 49]), (-1,[159, 24]), (-1,[129, 45]), (-1,[259, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(-1,[567, 49]), (-1,[679, 45]), (1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(-1,[36, 248]), (-1,[368, 24]), (1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(1,[137, 259]), (-1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 0 3 7 9
def clause : Clause := [[(1,[37, 269]), (-1,[379, 26]), (-1,[79, 236]), (-1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 6 2 3 5 7
def clause : Clause := [[(1,[235, 467]), (-1,[357, 246]), (-1,[257, 346]), (-1,[237, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 7 0 5 6 9
def clause : Clause := [[(1,[56, 479]), (-1,[569, 47]), (-1,[69, 457]), (-1,[59, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (1,[46]), (1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (2,0,1,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (3,4,5,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (8,4,5,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (2,7,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,4,5,6,8⟩
def clause : Clause := [[(-1,[245, 268]), (-1,[246, 258]), (1,[248, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(1,[23, 136]), (-1,[13, 236]), (-1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,5,6,9⟩
def clause : Clause := [[(1,[15, 169]), (-1,[16, 159]), (-1,[19, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [[(1,[26, 346]), (-1,[36, 246]), (-1,[46, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(1,[26, 367]), (-1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(1,[26, 468]), (-1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (-1,[268, 469]), (1,[269, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 3 2 1 6 8
def clause : Clause := [[(-1,[126, 38]), (1,[168, 23]), (-1,[268, 13]), (-1,[128, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 0 3 1 7
def clause : Clause := [[(-1,[13, 267]), (-1,[137, 26]), (-1,[17, 236]), (1,[37, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 7 0 4 5 6
def clause : Clause := [[(-1,[45, 267]), (-1,[456, 27]), (1,[56, 247]), (-1,[46, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(1,[135, 679]), (-1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [[(1,[24, 57]), (-1,[25, 47]), (-1,[27, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨0,2,4,5,9⟩
def clause : Clause := [[(-1,[24, 59]), (1,[25, 49]), (-1,[29, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(-1,[26, 368]), (-1,[36, 268]), (1,[68, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (1,[578, 24]), (-1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(-1,[14, 567]), (1,[147, 56]), (-1,[17, 456]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,3,4)
def clause : Clause := [[(1,[23]), (1,[34]), (-1,[24]), (-1,[234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(-1,[13]), (1,[16]), (-1,[36]), (1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.supportPent (0,6,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def rel : Relation := Relation.supportPent (4,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C134

namespace C135
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C135

namespace C136
def terms : SignedPoly := earSupportTerms (0,2,3,7,9) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C136

namespace C137
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨0,2,3,1,7⟩
def clause : Clause := [[(-1,[23, 17]), (-1,[12, 37]), (1,[27, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨0,5,1,6,9⟩
def clause : Clause := [[(1,[15, 69]), (-1,[56, 19]), (-1,[59, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (1,[256, 468]), (-1,[268, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 0 4 5 1 6 7
def clause : Clause := [[(-1,[156, 47]), (-1,[167, 45]), (-1,[567, 14]), (1,[157, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 6 8 2 4 5 7
def clause : Clause := [[(-1,[245, 678]), (-1,[457, 268]), (-1,[257, 468]), (1,[247, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(1,[46]), (-1,[68]), (-1,[48]), (1,[468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨0,2,1,6,7⟩
def clause : Clause := [[(-1,[12, 67]), (-1,[26, 17]), (1,[27, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(1,[14, 69]), (-1,[46, 19]), (-1,[49, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (-1,[25, 236]), (1,[26, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨2,0,5,6,8⟩
def clause : Clause := [[(-1,[25, 268]), (1,[26, 258]), (-1,[28, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨2,4,5,7,8⟩
def clause : Clause := [[(-1,[245, 278]), (1,[247, 258]), (-1,[248, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨2,4,6,7,8⟩
def clause : Clause := [[(-1,[246, 278]), (-1,[247, 268]), (1,[248, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(-1,[36, 468]), (-1,[46, 368]), (1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨6,2,3,4,8⟩
def clause : Clause := [[(1,[236, 468]), (-1,[246, 368]), (-1,[268, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [[(1,[135, 49]), (-1,[159, 34]), (-1,[139, 45]), (-1,[359, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 0 7 2 5 1 9
def clause : Clause := [[(1,[125, 79]), (-1,[159, 27]), (-1,[129, 57]), (-1,[259, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 2 4 0 5 6 9
def clause : Clause := [[(1,[56, 249]), (-1,[569, 24]), (-1,[69, 245]), (-1,[59, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(1,[24, 369]), (-1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 3 6 0 2 1 9
def clause : Clause := [[(-1,[12, 369]), (-1,[129, 36]), (-1,[19, 236]), (1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 5 9 0 4 6 7
def clause : Clause := [[(1,[46, 579]), (-1,[467, 59]), (-1,[67, 459]), (-1,[47, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 7 9 0 2 3 4
def clause : Clause := [[(-1,[23, 479]), (-1,[234, 79]), (1,[34, 279]), (-1,[24, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 7 9 0 2 3 6
def clause : Clause := [[(1,[23, 679]), (-1,[236, 79]), (-1,[36, 279]), (-1,[26, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (1,[46, 279]), (-1,[26, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(1,[26]), (1,[67]), (-1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,4,5,7,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,7,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C75.terms (by simpa [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,3,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C135.terms (by simpa [C135.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 0 2 3 7 9 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,7,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [34, 88, 76], ⟨26, false, (184489/1000000)⟩⟩, ⟨.polynomial 1, [22, 77, 71], ⟨346, false, (184837/500000)⟩⟩, ⟨.polynomial 2, [78, 69, 55], ⟨235, true, (403653/1000000)⟩⟩, ⟨.polynomial 2, [23, 79, 70], ⟨356, false, (230489/500000)⟩⟩, ⟨.polynomial 3, [20, 74, 65], ⟨468, false, (185697/500000)⟩⟩, ⟨.polynomial 4, [66, 65, 40], ⟨289, true, (24703/62500)⟩⟩, ⟨.polynomial 5, [62, 55, 48], ⟨349, true, (72311/200000)⟩⟩, ⟨.polynomial 6, [103, 91, 100, 96, 39], ⟨13, true, (138607/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (138607/1000000)⟩, ⟨349, true, (72311/200000)⟩, ⟨289, true, (24703/62500)⟩, ⟨468, false, (185697/500000)⟩, ⟨356, false, (230489/500000)⟩, ⟨235, true, (403653/1000000)⟩, ⟨346, false, (184837/500000)⟩, ⟨26, false, (184489/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [101, 85, 100, 89, 38], ⟨18, true, (111281/1000000)⟩⟩, ⟨.polynomial 8, [105, 79, 104, 85, 30], ⟨26, true, (123937/1000000)⟩⟩, ⟨.polynomial 8, [106, 80, 105, 86, 9], ⟨234, true, (74659/200000)⟩⟩, ⟨.polynomial 9, [106, 72, 103, 81, 10], ⟨248, true, (74659/200000)⟩⟩, ⟨.polynomial 10, [83, 73, 82, 76, 28], ⟨126, true, (173333/1000000)⟩⟩, ⟨.polynomial 11, [83, 7, 82, 74, 29], ⟨269, true, (136057/1000000)⟩⟩, ⟨.polynomial 12, [104, 90, 102, 3, 48], ⟨346, true, (110053/500000)⟩⟩, ⟨.polynomial 13, [104, 91, 103, 12, 49], ⟨356, true, (27493/100000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (27493/100000)⟩, ⟨346, true, (110053/500000)⟩, ⟨269, true, (136057/1000000)⟩, ⟨126, true, (173333/1000000)⟩, ⟨248, true, (74659/200000)⟩, ⟨234, true, (74659/200000)⟩, ⟨26, true, (123937/1000000)⟩, ⟨18, true, (111281/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [112, 68, 105, 90, 36], ⟨38, true, (139519/1000000)⟩⟩, ⟨.polynomial 15, [113, 68, 9, 92, 36], ⟨37, true, (1817/15625)⟩⟩, ⟨.polynomial 16, [106, 93, 0, 94, 52], ⟨367, true, (3969/40000)⟩⟩, ⟨.polynomial 17, [107, 92, 106, 95, 53], ⟨369, true, (80551/500000)⟩⟩, ⟨.polynomial 18, [116, 69, 107, 95, 37], ⟨37, true, (22793/125000)⟩⟩, ⟨.polynomial 19, [110, 76, 4, 79, 50], ⟨358, true, (3133/31250)⟩⟩, ⟨.polynomial 20, [14, 6, 110, 76, 50], ⟨136, true, (115947/1000000)⟩⟩, ⟨.polynomial 21, [112, 73, 111, 1, 19], ⟨38, true, (19969/125000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (19969/125000)⟩, ⟨136, true, (115947/1000000)⟩, ⟨358, true, (3133/31250)⟩, ⟨37, true, (22793/125000)⟩, ⟨369, true, (80551/500000)⟩, ⟨367, true, (3969/40000)⟩, ⟨37, true, (1817/15625)⟩, ⟨38, true, (139519/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [82, 74, 79, 8, 22], ⟨358, true, (101751/1000000)⟩⟩, ⟨.polynomial 23, [82, 75, 80, 2, 23], ⟨138, true, (83713/500000)⟩⟩, ⟨.polynomial 24, [81, 6, 19, 76, 24], ⟨389, true, (65743/500000)⟩⟩, ⟨.polynomial 25, [120, 70, 108, 98, 38], ⟨14, true, (28201/200000)⟩⟩, ⟨.polynomial 26, [20, 68, 109, 82, 30], ⟨15, true, (123521/1000000)⟩⟩, ⟨.polynomial 26, [21, 69, 110, 83, 55], ⟨139, true, (209021/1000000)⟩⟩, ⟨.polynomial 27, [101, 70, 93, 78, 45], ⟨149, true, (27013/250000)⟩⟩, ⟨.polynomial 28, [119, 18, 114, 107, 30], ⟨136, true, (134257/1000000)⟩⟩]
def state3 : List Endpoint := [⟨136, true, (134257/1000000)⟩, ⟨149, true, (27013/250000)⟩, ⟨139, true, (209021/1000000)⟩, ⟨15, true, (123521/1000000)⟩, ⟨14, true, (28201/200000)⟩, ⟨389, true, (65743/500000)⟩, ⟨138, true, (83713/500000)⟩, ⟨358, true, (101751/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [120, 18, 112, 108, 31], ⟨369, true, (40721/250000)⟩⟩, ⟨.polynomial 30, [109, 80, 103, 17, 31], ⟨256, true, (5407/50000)⟩⟩, ⟨.polynomial 31, [106, 10, 79, 130, 22, 123, 63], ⟨258, true, (384979/1000000)⟩⟩, ⟨.polynomial 32, [105, 11, 96, 125, 23, 123, 69], ⟨468, true, (130103/500000)⟩⟩, ⟨.polynomial 33, [2, 12, 97, 125, 1, 124, 70], ⟨568, true, (316871/1000000)⟩⟩, ⟨.polynomial 34, [99, 13, 96, 125, 98, 16, 71], ⟨678, true, (155907/1000000)⟩⟩, ⟨.polynomial 35, [99, 125, 32, 126, 24, 14, 72], ⟨689, true, (120339/500000)⟩⟩, ⟨.polynomial 36, [36, 124, 105, 129, 114, 125, 72], ⟨357, true, (198659/1000000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (198659/1000000)⟩, ⟨689, true, (120339/500000)⟩, ⟨678, true, (155907/1000000)⟩, ⟨568, true, (316871/1000000)⟩, ⟨468, true, (130103/500000)⟩, ⟨258, true, (384979/1000000)⟩, ⟨256, true, (5407/50000)⟩, ⟨369, true, (40721/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [80, 135, 103, 126, 105, 12, 55], ⟨49, true, (2907/20000)⟩⟩, ⟨.polynomial 38, [80, 0, 77, 127, 79, 126, 68], ⟨579, true, (1528/15625)⟩⟩, ⟨.polynomial 39, [130, 30, 92, 137, 18, 112, 63], ⟨68, true, (20807/125000)⟩⟩, ⟨.polynomial 40, [11, 31, 93, 114, 17, 113, 64], ⟨168, true, (225317/1000000)⟩⟩, ⟨.polynomial 41, [16, 110, 126, 116, 129, 112, 76], ⟨147, true, (25093/200000)⟩⟩, ⟨.polynomial 42, [82, 42, 94, 113, 15, 111, 58], ⟨137, true, (20633/125000)⟩⟩, ⟨.polynomial 43, [104, 36, 132, 122, 135, 116, 75], ⟨256, true, (58983/500000)⟩⟩, ⟨.polynomial 44, [96, 37, 125, 123, 134, 109, 57], ⟨37, true, (1879/10000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (1879/10000)⟩, ⟨256, true, (58983/500000)⟩, ⟨137, true, (20633/125000)⟩, ⟨147, true, (25093/200000)⟩, ⟨168, true, (225317/1000000)⟩, ⟨68, true, (20807/125000)⟩, ⟨579, true, (1528/15625)⟩, ⟨49, true, (2907/20000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨37, true, (1879/10000)⟩, ⟨256, true, (58983/500000)⟩, ⟨137, true, (20633/125000)⟩, ⟨147, true, (25093/200000)⟩, ⟨168, true, (225317/1000000)⟩, ⟨68, true, (20807/125000)⟩, ⟨579, true, (1528/15625)⟩, ⟨357, true, (198659/1000000)⟩, ⟨689, true, (120339/500000)⟩, ⟨678, true, (155907/1000000)⟩, ⟨568, true, (316871/1000000)⟩, ⟨468, true, (130103/500000)⟩, ⟨369, true, (40721/250000)⟩, ⟨149, true, (27013/250000)⟩, ⟨139, true, (209021/1000000)⟩, ⟨15, true, (123521/1000000)⟩, ⟨14, true, (28201/200000)⟩, ⟨389, true, (65743/500000)⟩, ⟨138, true, (83713/500000)⟩, ⟨358, true, (101751/1000000)⟩, ⟨38, true, (19969/125000)⟩, ⟨367, true, (3969/40000)⟩, ⟨356, true, (27493/100000)⟩, ⟨346, true, (110053/500000)⟩, ⟨269, true, (136057/1000000)⟩, ⟨126, true, (173333/1000000)⟩, ⟨26, true, (123937/1000000)⟩, ⟨18, true, (111281/1000000)⟩, ⟨13, true, (138607/1000000)⟩, ⟨349, true, (72311/200000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨169, false, (53948983323/125000000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨137, false, (401935693681/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨349, false, (176475777609/250000000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨278, false, (243924497943/500000000000)⟩, ⟨129, false, (120853647193/250000000000)⟩, ⟨126, false, (56050513863/200000000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨239, false, (323489/500000)⟩, ⟨237, false, (106405560259/250000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨46, false, (143255079199/250000000000)⟩, ⟨34, false, (821800212339/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨28, false, (140349062747/250000000000)⟩, ⟨25, false, (65123332087/100000000000)⟩, ⟨24, false, (674961991953/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (440285158433/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (154928340357/1000000000000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274785979073/500000000000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (133910114461/250000000000)⟩, ⟨249, true, (21010422179/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨239, true, (19496927919/62500000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (31151910459/125000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (37412971109/200000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨34, true, (31472023/62500000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (105026745307/250000000000)⟩, ⟨24, true, (115381561/250000000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 29, 32, 33, 34, 35, 38, 39, 40, 41, 43, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 86, 88, 89, 92, 93, 94, 95, 96, 97, 98, 102, 103, 105, 106, 109, 110, 111, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [95, 2, 69, 28, 94, 74, 38], ⟨57, true, (153/1250)⟩⟩, ⟨.polynomial 46, [86, 98, 17, 90, 102, 24, 63], ⟨136, true, (137931/1000000)⟩⟩, ⟨.polynomial 47, [17, 74, 67, 2, 95, 9, 36], ⟨59, true, (59011/500000)⟩⟩, ⟨.polynomial 48, [85, 75, 68, 91, 83, 10, 46], ⟨137, true, (87617/500000)⟩⟩, ⟨.polynomial 49, [92, 17, 76, 89, 91, 7, 42], ⟨279, true, (149963/1000000)⟩⟩, ⟨.polynomial 50, [12, 89, 86, 28, 93, 75, 55], ⟨467, true, (63503/500000)⟩⟩, ⟨.polynomial 51, [70, 100, 98, 75, 3, 0, 61], ⟨479, true, (99401/1000000)⟩⟩, ⟨.polynomial 52, [106, 72, 36, 22, 103, 78, 43], ⟨49, true, (158579/1000000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (158579/1000000)⟩, ⟨479, true, (99401/1000000)⟩, ⟨467, true, (63503/500000)⟩, ⟨279, true, (149963/1000000)⟩, ⟨137, true, (87617/500000)⟩, ⟨59, true, (59011/500000)⟩, ⟨136, true, (137931/1000000)⟩, ⟨57, true, (153/1250)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [34, 105, 97], ⟨23, true, (309937/1000000)⟩⟩, ⟨.polynomial 54, [40, 66, 93], ⟨24, false, (66451/100000)⟩⟩, ⟨.polynomial 54, [113, 41, 94], ⟨46, true, (370037/1000000)⟩⟩, ⟨.polynomial 55, [37, 16, 89], ⟨28, true, (383393/1000000)⟩⟩, ⟨.polynomial 56, [101, 96, 35], ⟨234, true, (203053/500000)⟩⟩, ⟨.polynomial 57, [102, 14, 35], ⟨235, true, (60737/125000)⟩⟩, ⟨.polynomial 58, [103, 39, 12], ⟨123, true, (50533/125000)⟩⟩, ⟨.polynomial 59, [104, 94, 36], ⟨237, true, (11409/40000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (11409/40000)⟩, ⟨123, true, (50533/125000)⟩, ⟨235, true, (60737/125000)⟩, ⟨234, true, (203053/500000)⟩, ⟨28, true, (383393/1000000)⟩, ⟨46, true, (370037/1000000)⟩, ⟨24, false, (66451/100000)⟩, ⟨23, true, (309937/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [105, 40, 28], ⟨239, true, (391941/1000000)⟩⟩, ⟨.polynomial 61, [102, 101, 59], ⟨146, true, (452693/1000000)⟩⟩, ⟨.polynomial 62, [102, 96, 29], ⟨248, true, (223103/500000)⟩⟩, ⟨.polynomial 63, [20, 97, 29], ⟨258, true, (527837/1000000)⟩⟩, ⟨.polynomial 64, [101, 15, 26], ⟨259, true, (68151/200000)⟩⟩, ⟨.polynomial 65, [46, 99, 25], ⟨128, true, (9833/20000)⟩⟩, ⟨.polynomial 66, [101, 100, 31], ⟨278, true, (341907/1000000)⟩⟩, ⟨.polynomial 67, [101, 47, 31], ⟨289, true, (93947/200000)⟩⟩]
def state8 : List Endpoint := [⟨289, true, (93947/200000)⟩, ⟨278, true, (341907/1000000)⟩, ⟨128, true, (9833/20000)⟩, ⟨259, true, (68151/200000)⟩, ⟨258, true, (527837/1000000)⟩, ⟨248, true, (223103/500000)⟩, ⟨146, true, (452693/1000000)⟩, ⟨239, true, (391941/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 68, [31, 96, 30], ⟨359, true, (389451/1000000)⟩⟩, ⟨.polynomial 69, [16, 73], ⟨27, true, (90493/500000)⟩⟩, ⟨.polynomial 70, [5, 87], ⟨59, true, (123833/1000000)⟩⟩, ⟨.polynomial 71, [14, 75], ⟨347, true, (29643/125000)⟩⟩, ⟨.polynomial 72, [13, 76], ⟨127, true, (59017/250000)⟩⟩, ⟨.polynomial 73, [10, 69], ⟨478, true, (116709/500000)⟩⟩, ⟨.polynomial 74, [7, 76], ⟨247, true, (77807/500000)⟩⟩, ⟨.polynomial 75, [18], ⟨123, true, (203053/500000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (203053/500000)⟩, ⟨247, true, (77807/500000)⟩, ⟨478, true, (116709/500000)⟩, ⟨127, true, (59017/250000)⟩, ⟨347, true, (29643/125000)⟩, ⟨59, true, (123833/1000000)⟩, ⟨27, true, (90493/500000)⟩, ⟨359, true, (389451/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 2,1, false⟩, [95, 121, 129, 58, 133, 81], ⟨126, false, (253359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,4, false⟩, [96, 122, 130, 59, 132, 20], ⟨346, true, (114171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [97, 123, 131, 60, 132, 20], ⟨356, true, (147787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [98, 124, 132, 61, 35, 19], ⟨367, true, (118763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [99, 125, 133, 62, 132, 19], ⟨369, true, (90591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [100, 126, 134, 63, 132, 123, 114], ⟨456, true, (159921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [101, 127, 135, 64, 65, 16, 56], ⟨168, true, (112771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [102, 128, 136, 65, 129, 15, 56], ⟨689, true, (49189/200000)⟩⟩]
def state10 : List Endpoint := [⟨689, true, (49189/200000)⟩, ⟨168, true, (112771/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨369, true, (90591/500000)⟩, ⟨367, true, (118763/1000000)⟩, ⟨356, true, (147787/500000)⟩, ⟨346, true, (114171/500000)⟩, ⟨126, false, (253359/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨689, true, (49189/200000)⟩, ⟨168, true, (112771/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨369, true, (90591/500000)⟩, ⟨367, true, (118763/1000000)⟩, ⟨356, true, (147787/500000)⟩, ⟨346, true, (114171/500000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨123, true, (203053/500000)⟩, ⟨247, true, (77807/500000)⟩, ⟨478, true, (116709/500000)⟩, ⟨127, true, (59017/250000)⟩, ⟨347, true, (29643/125000)⟩, ⟨59, true, (123833/1000000)⟩, ⟨27, true, (90493/500000)⟩, ⟨359, true, (389451/1000000)⟩, ⟨289, true, (93947/200000)⟩, ⟨278, true, (341907/1000000)⟩, ⟨128, true, (9833/20000)⟩, ⟨258, true, (527837/1000000)⟩, ⟨146, true, (452693/1000000)⟩, ⟨234, true, (203053/500000)⟩, ⟨28, true, (383393/1000000)⟩, ⟨46, true, (370037/1000000)⟩, ⟨24, false, (66451/100000)⟩, ⟨23, true, (309937/1000000)⟩, ⟨49, true, (158579/1000000)⟩, ⟨479, true, (99401/1000000)⟩, ⟨279, true, (149963/1000000)⟩, ⟨137, true, (87617/500000)⟩, ⟨136, true, (137931/1000000)⟩, ⟨57, true, (153/1250)⟩, ⟨37, true, (1879/10000)⟩, ⟨147, true, (25093/200000)⟩, ⟨68, true, (20807/125000)⟩, ⟨357, true, (198659/1000000)⟩, ⟨568, true, (316871/1000000)⟩, ⟨468, true, (130103/500000)⟩, ⟨149, true, (27013/250000)⟩, ⟨139, true, (209021/1000000)⟩, ⟨15, true, (123521/1000000)⟩, ⟨14, true, (28201/200000)⟩, ⟨358, true, (101751/1000000)⟩, ⟨38, true, (19969/125000)⟩, ⟨13, true, (138607/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨169, false, (53948983323/125000000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨349, false, (176475777609/250000000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨129, false, (120853647193/250000000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨239, false, (323489/500000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨34, false, (821800212339/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨28, false, (140349062747/250000000000)⟩, ⟨25, false, (65123332087/100000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (440285158433/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274785979073/500000000000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (133910114461/250000000000)⟩, ⟨249, true, (21010422179/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (105026745307/250000000000)⟩, ⟨24, true, (115381561/250000000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 43, 45, 47, 50, 51, 53, 54, 55, 56, 59, 60, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 129, 131, 133, 134, 135, 136, 137, 138, 140, 141, 142, 143] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,8, true⟩, [24, 9, 97, 14, 70, 58], ⟨278, false, (240869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [72, 89, 32, 15, 97, 88, 74], ⟨179, true, (1736/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [70, 14, 99, 34, 42, 83, 80], ⟨157, true, (190011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 9, 94, 97, 106, 47, 44], ⟨16, true, (108667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [66, 10, 95, 98, 106, 103, 30], ⟨69, true, (200281/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [67, 11, 96, 99, 13, 97], ⟨126, true, (175071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 12, 97, 100, 94, 41, 83], ⟨567, true, (110683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [69, 13, 98, 101, 94, 46, 45], ⟨169, true, (39587/250000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (39587/250000)⟩, ⟨567, true, (110683/1000000)⟩, ⟨126, true, (175071/1000000)⟩, ⟨69, true, (200281/1000000)⟩, ⟨16, true, (108667/1000000)⟩, ⟨157, true, (190011/1000000)⟩, ⟨179, true, (1736/15625)⟩, ⟨278, false, (240869/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 38, 2, 102, 36, 87, 6], ⟨679, true, (110169/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [67, 46, 94, 100, 114, 31], ⟨26, true, (140973/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [68, 47, 95, 101, 103, 29], ⟨256, true, (121759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [69, 48, 96, 102, 103, 29], ⟨126, true, (47201/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [70, 49, 97, 103, 102, 28], ⟨269, true, (29697/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [71, 50, 98, 104, 75, 95], ⟨346, false, (354731/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [72, 51, 99, 105, 75, 98, 56], ⟨356, false, (24531/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,8, false⟩, [73, 52, 100, 106, 71, 91], ⟨568, false, (230069/500000)⟩⟩]
def state12 : List Endpoint := [⟨568, false, (230069/500000)⟩, ⟨356, false, (24531/62500)⟩, ⟨346, false, (354731/1000000)⟩, ⟨269, true, (29697/200000)⟩, ⟨126, true, (47201/250000)⟩, ⟨256, true, (121759/1000000)⟩, ⟨26, true, (140973/1000000)⟩, ⟨679, true, (110169/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [73, 13, 27, 104, 37, 100, 99], ⟨347, true, (244327/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [74, 14, 28, 105, 108, 19, 37], ⟨467, true, (15471/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 51, 47, 1, 33, 93, 91], ⟨579, true, (27261/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,6, false⟩, [70, 46, 98, 2, 119, 42, 14], ⟨67, true, (16663/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [69, 1, 99, 55, 45, 124, 122], ⟨27, true, (49709/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,3, false⟩, [70, 2, 100, 56, 122, 120], ⟨37, true, (100347/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 3, 101, 57, 66, 62, 118], ⟨17, true, (21399/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [72, 4, 102, 58, 31, 112, 110], ⟨127, true, (142389/500000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (142389/500000)⟩, ⟨17, true, (21399/200000)⟩, ⟨37, true, (100347/500000)⟩, ⟨27, true, (49709/200000)⟩, ⟨67, true, (16663/100000)⟩, ⟨579, true, (27261/200000)⟩, ⟨467, true, (15471/100000)⟩, ⟨347, true, (244327/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [73, 5, 103, 59, 54, 98, 16], ⟨167, true, (93831/500000)⟩⟩, ⟨.polynomial 0, [15, 125, 119], ⟨23, true, (326973/1000000)⟩⟩, ⟨.polynomial 76, [5, 123, 35], ⟨24, true, (497159/1000000)⟩⟩, ⟨.polynomial 77, [6, 58, 115], ⟨25, true, (92789/200000)⟩⟩, ⟨.polynomial 78, [18, 62, 113], ⟨28, true, (400429/1000000)⟩⟩, ⟨.polynomial 79, [7, 126, 12], ⟨34, true, (538021/1000000)⟩⟩, ⟨.polynomial 80, [127, 10, 12], ⟨46, true, (20717/50000)⟩⟩, ⟨.polynomial 81, [128, 126, 41], ⟨48, true, (209709/500000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (209709/500000)⟩, ⟨46, true, (20717/50000)⟩, ⟨34, true, (538021/1000000)⟩, ⟨28, true, (400429/1000000)⟩, ⟨25, true, (92789/200000)⟩, ⟨24, true, (497159/1000000)⟩, ⟨23, true, (326973/1000000)⟩, ⟨167, true, (93831/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨48, true, (209709/500000)⟩, ⟨46, true, (20717/50000)⟩, ⟨34, true, (538021/1000000)⟩, ⟨28, true, (400429/1000000)⟩, ⟨25, true, (92789/200000)⟩, ⟨24, true, (497159/1000000)⟩, ⟨23, true, (326973/1000000)⟩, ⟨167, true, (93831/500000)⟩, ⟨127, true, (142389/500000)⟩, ⟨17, true, (21399/200000)⟩, ⟨27, true, (49709/200000)⟩, ⟨67, true, (16663/100000)⟩, ⟨579, true, (27261/200000)⟩, ⟨467, true, (15471/100000)⟩, ⟨347, true, (244327/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨356, false, (24531/62500)⟩, ⟨346, false, (354731/1000000)⟩, ⟨269, true, (29697/200000)⟩, ⟨126, true, (47201/250000)⟩, ⟨256, true, (121759/1000000)⟩, ⟨679, true, (110169/1000000)⟩, ⟨567, true, (110683/1000000)⟩, ⟨69, true, (200281/1000000)⟩, ⟨16, true, (108667/1000000)⟩, ⟨157, true, (190011/1000000)⟩, ⟨179, true, (1736/15625)⟩, ⟨278, false, (240869/500000)⟩, ⟨689, true, (49189/200000)⟩, ⟨168, true, (112771/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨369, true, (90591/500000)⟩, ⟨367, true, (118763/1000000)⟩, ⟨356, true, (147787/500000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨59, true, (123833/1000000)⟩, ⟨278, true, (341907/1000000)⟩, ⟨24, false, (66451/100000)⟩, ⟨479, true, (99401/1000000)⟩, ⟨136, true, (137931/1000000)⟩, ⟨68, true, (20807/125000)⟩, ⟨357, true, (198659/1000000)⟩, ⟨568, true, (316871/1000000)⟩, ⟨149, true, (27013/250000)⟩, ⟨15, true, (123521/1000000)⟩, ⟨14, true, (28201/200000)⟩, ⟨38, true, (19969/125000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨169, false, (53948983323/125000000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨129, false, (120853647193/250000000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨239, false, (323489/500000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨34, false, (821800212339/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨25, false, (65123332087/100000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 45, 49, 56, 59, 62, 66, 67, 68, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [90, 20, 33], ⟨235, true, (510333/1000000)⟩⟩, ⟨.polynomial 82, [91, 20, 40], ⟨123, true, (83947/200000)⟩⟩, ⟨.polynomial 83, [92, 86, 34], ⟨237, true, (304763/1000000)⟩⟩, ⟨.polynomial 84, [93, 21, 34], ⟨239, true, (422667/1000000)⟩⟩, ⟨.polynomial 85, [90, 12, 29], ⟨125, true, (567789/1000000)⟩⟩, ⟨.polynomial 86, [25, 88, 47], ⟨258, true, (53163/100000)⟩⟩, ⟨.polynomial 87, [25, 89, 35], ⟨128, true, (253673/500000)⟩⟩, ⟨.polynomial 4, [90, 25, 35], ⟨289, true, (48743/100000)⟩⟩]
def state15 : List Endpoint := [⟨289, true, (48743/100000)⟩, ⟨128, true, (253673/500000)⟩, ⟨258, true, (53163/100000)⟩, ⟨125, true, (567789/1000000)⟩, ⟨239, true, (422667/1000000)⟩, ⟨237, true, (304763/1000000)⟩, ⟨123, true, (83947/200000)⟩, ⟨235, true, (510333/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [22, 86, 46], ⟨349, true, (54591/125000)⟩⟩, ⟨.polynomial 88, [50, 87, 21], ⟨359, true, (106991/250000)⟩⟩, ⟨.polynomial 89, [23, 48, 31], ⟨469, true, (9107/25000)⟩⟩, ⟨.polynomial 90, [36, 33, 18], ⟨156, true, (122089/250000)⟩⟩, ⟨.polynomial 91, [34, 24, 33], ⟨569, true, (357157/1000000)⟩⟩, ⟨.polynomial 6, [19, 57, 112, 110, 84], ⟨13, true, (80391/500000)⟩⟩, ⟨.polynomial 92, [113, 14, 17, 59, 51], ⟨18, true, (143667/1000000)⟩⟩, ⟨.polynomial 93, [19, 107, 114, 50, 85], ⟨15, true, (123829/1000000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (123829/1000000)⟩, ⟨18, true, (143667/1000000)⟩, ⟨13, true, (80391/500000)⟩, ⟨569, true, (357157/1000000)⟩, ⟨156, true, (122089/250000)⟩, ⟨469, true, (9107/25000)⟩, ⟨359, true, (106991/250000)⟩, ⟨349, true, (54591/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [21, 99, 19, 103, 75], ⟨26, true, (468/3125)⟩⟩, ⟨.polynomial 9, [22, 100, 20, 104, 65], ⟨248, true, (452469/1000000)⟩⟩, ⟨.polynomial 94, [107, 101, 105, 12, 77], ⟨256, true, (15299/125000)⟩⟩, ⟨.polynomial 10, [107, 102, 106, 12, 78], ⟨126, true, (191423/1000000)⟩⟩, ⟨.polynomial 13, [117, 110, 116, 19, 92], ⟨356, true, (75427/250000)⟩⟩, ⟨.polynomial 95, [7, 111, 117, 19, 93], ⟨136, true, (145721/1000000)⟩⟩, ⟨.polynomial 17, [118, 18, 117, 112, 94], ⟨369, true, (94447/500000)⟩⟩, ⟨.polynomial 18, [29, 101, 118, 20, 83], ⟨37, true, (1619/8000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (1619/8000)⟩, ⟨369, true, (94447/500000)⟩, ⟨136, true, (145721/1000000)⟩, ⟨356, true, (75427/250000)⟩, ⟨126, true, (191423/1000000)⟩, ⟨256, true, (15299/125000)⟩, ⟨248, true, (452469/1000000)⟩, ⟨26, true, (468/3125)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [121, 105, 70, 106, 93], ⟨358, true, (20689/200000)⟩⟩, ⟨.polynomial 21, [122, 104, 121, 0, 41], ⟨38, true, (188381/1000000)⟩⟩, ⟨.polynomial 22, [108, 105, 107, 5, 43], ⟨358, true, (56529/500000)⟩⟩, ⟨.polynomial 96, [107, 106, 0, 5, 43], ⟨138, true, (202031/1000000)⟩⟩, ⟨.polynomial 97, [125, 101, 12, 18, 80], ⟨59, true, (134769/1000000)⟩⟩, ⟨.polynomial 25, [128, 72, 121, 117, 84], ⟨14, true, (1439/10000)⟩⟩, ⟨.polynomial 26, [16, 103, 122, 110, 98], ⟨139, true, (107357/500000)⟩⟩, ⟨.polynomial 98, [55, 104, 123, 19, 80], ⟨15, true, (128647/1000000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (128647/1000000)⟩, ⟨139, true, (107357/500000)⟩, ⟨14, true, (1439/10000)⟩, ⟨59, true, (134769/1000000)⟩, ⟨138, true, (202031/1000000)⟩, ⟨358, true, (56529/500000)⟩, ⟨38, true, (188381/1000000)⟩, ⟨358, true, (20689/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨15, true, (128647/1000000)⟩, ⟨139, true, (107357/500000)⟩, ⟨14, true, (1439/10000)⟩, ⟨59, true, (134769/1000000)⟩, ⟨138, true, (202031/1000000)⟩, ⟨358, true, (56529/500000)⟩, ⟨38, true, (188381/1000000)⟩, ⟨37, true, (1619/8000)⟩, ⟨369, true, (94447/500000)⟩, ⟨356, true, (75427/250000)⟩, ⟨126, true, (191423/1000000)⟩, ⟨256, true, (15299/125000)⟩, ⟨248, true, (452469/1000000)⟩, ⟨26, true, (468/3125)⟩, ⟨18, true, (143667/1000000)⟩, ⟨13, true, (80391/500000)⟩, ⟨569, true, (357157/1000000)⟩, ⟨156, true, (122089/250000)⟩, ⟨469, true, (9107/25000)⟩, ⟨349, true, (54591/125000)⟩, ⟨289, true, (48743/100000)⟩, ⟨128, true, (253673/500000)⟩, ⟨258, true, (53163/100000)⟩, ⟨125, true, (567789/1000000)⟩, ⟨237, true, (304763/1000000)⟩, ⟨123, true, (83947/200000)⟩, ⟨235, true, (510333/1000000)⟩, ⟨46, true, (20717/50000)⟩, ⟨34, true, (538021/1000000)⟩, ⟨24, true, (497159/1000000)⟩, ⟨127, true, (142389/500000)⟩, ⟨17, true, (21399/200000)⟩, ⟨27, true, (49709/200000)⟩, ⟨67, true, (16663/100000)⟩, ⟨579, true, (27261/200000)⟩, ⟨467, true, (15471/100000)⟩, ⟨347, true, (244327/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨346, false, (354731/1000000)⟩, ⟨567, true, (110683/1000000)⟩, ⟨69, true, (200281/1000000)⟩, ⟨16, true, (108667/1000000)⟩, ⟨179, true, (1736/15625)⟩, ⟨278, false, (240869/500000)⟩, ⟨689, true, (49189/200000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨278, true, (341907/1000000)⟩, ⟨24, false, (66451/100000)⟩, ⟨68, true, (20807/125000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨25, false, (65123332087/100000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 37, 40, 41, 42, 43, 44, 45, 46, 47, 49, 54, 55, 56, 58, 59, 60, 62, 66, 68, 69, 72, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [95, 86, 27, 89, 51], ⟨346, true, (255747/1000000)⟩⟩, ⟨.polynomial 28, [96, 11, 42, 90, 52], ⟨136, true, (151273/1000000)⟩⟩, ⟨.polynomial 100, [97, 85, 35, 91, 53], ⟨367, true, (65439/500000)⟩⟩, ⟨.polynomial 101, [54, 53, 52, 89, 85], ⟨46, false, (285149/500000)⟩⟩, ⟨.polynomial 102, [90, 48, 86, 22, 54], ⟨269, true, (30561/200000)⟩⟩, ⟨.polynomial 32, [91, 11, 87, 33, 17, 100, 76], ⟨468, true, (295919/1000000)⟩⟩, ⟨.polynomial 33, [17, 12, 88, 102, 28, 101, 77], ⟨568, true, (184643/500000)⟩⟩, ⟨.polynomial 103, [17, 13, 89, 22, 28, 102, 78], ⟨168, true, (53009/200000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (53009/200000)⟩, ⟨568, true, (184643/500000)⟩, ⟨468, true, (295919/1000000)⟩, ⟨269, true, (30561/200000)⟩, ⟨46, false, (285149/500000)⟩, ⟨367, true, (65439/500000)⟩, ⟨136, true, (151273/1000000)⟩, ⟨346, true, (255747/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [91, 14, 55, 103, 90, 15, 79], ⟨678, true, (22989/125000)⟩⟩, ⟨.polynomial 35, [91, 103, 29, 104, 4, 15, 80], ⟨689, true, (282847/1000000)⟩⟩, ⟨.polynomial 36, [36, 102, 95, 38, 34, 103, 58], ⟨357, true, (228447/1000000)⟩⟩, ⟨.polynomial 39, [106, 23, 89, 40, 17, 97, 74], ⟨68, true, (95231/500000)⟩⟩, ⟨.polynomial 41, [14, 97, 43, 100, 104, 35, 82], ⟨147, true, (134809/1000000)⟩⟩, ⟨.polynomial 42, [55, 39, 90, 36, 14, 98, 70], ⟨137, true, (200119/1000000)⟩⟩, ⟨.polynomial 104, [29, 97, 0, 27, 45, 103, 60], ⟨37, true, (108291/500000)⟩⟩, ⟨.polynomial 105, [108, 98, 60, 47, 42, 100, 82], ⟨247, true, (5051/31250)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (5051/31250)⟩, ⟨37, true, (108291/500000)⟩, ⟨137, true, (200119/1000000)⟩, ⟨147, true, (134809/1000000)⟩, ⟨68, true, (95231/500000)⟩, ⟨357, true, (228447/1000000)⟩, ⟨689, true, (282847/1000000)⟩, ⟨678, true, (22989/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 45, [109, 2, 91, 31, 108, 95, 71], ⟨57, true, (66037/500000)⟩⟩, ⟨.polynomial 51, [33, 109, 57, 92, 20, 52, 84], ⟨479, true, (30967/250000)⟩⟩, ⟨.polynomial 52, [46, 90, 37, 18, 112, 94, 72], ⟨49, true, (175501/1000000)⟩⟩, ⟨.polynomial 106, [115, 61, 19, 96, 34, 53, 73], ⟨79, true, (63597/500000)⟩⟩, ⟨.polynomial 107, [46, 62, 43, 97, 45, 54, 74], ⟨279, true, (47881/250000)⟩⟩, ⟨.polynomial 108, [38, 98, 19, 55, 30, 63, 75], ⟨679, true, (28593/250000)⟩⟩, ⟨.polynomial 53, [35, 117, 111], ⟨23, true, (4197/12500)⟩⟩, ⟨.polynomial 54, [74, 19, 109], ⟨24, false, (661787/1000000)⟩⟩]
def state21 : List Endpoint := [⟨24, false, (661787/1000000)⟩, ⟨23, true, (4197/12500)⟩, ⟨679, true, (28593/250000)⟩, ⟨279, true, (47881/250000)⟩, ⟨79, true, (63597/500000)⟩, ⟨49, true, (175501/1000000)⟩, ⟨479, true, (30967/250000)⟩, ⟨57, true, (66037/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 109, [56, 116, 8], ⟨24, true, (503177/1000000)⟩⟩, ⟨.polynomial 110, [76, 92, 36], ⟨25, false, (129789/200000)⟩⟩, ⟨.polynomial 111, [58, 9, 111], ⟨25, true, (473619/1000000)⟩⟩, ⟨.polynomial 55, [40, 15, 109], ⟨28, true, (216611/500000)⟩⟩, ⟨.polynomial 112, [11, 61, 67], ⟨56, true, (409387/1000000)⟩⟩, ⟨.polynomial 56, [118, 115, 28], ⟨234, true, (441747/1000000)⟩⟩, ⟨.polynomial 57, [119, 41, 39], ⟨235, true, (5171/10000)⟩⟩, ⟨.polynomial 59, [120, 114, 28], ⟨237, true, (158439/500000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (158439/500000)⟩, ⟨235, true, (5171/10000)⟩, ⟨234, true, (441747/1000000)⟩, ⟨56, true, (409387/1000000)⟩, ⟨28, true, (216611/500000)⟩, ⟨25, true, (473619/1000000)⟩, ⟨25, false, (129789/200000)⟩, ⟨24, true, (503177/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [121, 27, 40], ⟨239, true, (434699/1000000)⟩⟩, ⟨.polynomial 62, [119, 115, 27], ⟨248, true, (481919/1000000)⟩⟩, ⟨.polynomial 113, [18, 13, 16], ⟨249, true, (14907/31250)⟩⟩, ⟨.polynomial 63, [46, 117, 28], ⟨258, true, (292339/500000)⟩⟩, ⟨.polynomial 64, [121, 15, 70], ⟨259, true, (420829/1000000)⟩⟩, ⟨.polynomial 65, [47, 119, 29], ⟨128, true, (137367/250000)⟩⟩, ⟨.polynomial 66, [121, 120, 29], ⟨278, true, (46239/125000)⟩⟩, ⟨.polynomial 67, [121, 34, 29], ⟨289, true, (132163/250000)⟩⟩]
def state23 : List Endpoint := [⟨289, true, (132163/250000)⟩, ⟨278, true, (46239/125000)⟩, ⟨128, true, (137367/250000)⟩, ⟨259, true, (420829/1000000)⟩, ⟨258, true, (292339/500000)⟩, ⟨249, true, (14907/31250)⟩, ⟨248, true, (481919/1000000)⟩, ⟨239, true, (434699/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨289, true, (132163/250000)⟩, ⟨278, true, (46239/125000)⟩, ⟨128, true, (137367/250000)⟩, ⟨259, true, (420829/1000000)⟩, ⟨258, true, (292339/500000)⟩, ⟨249, true, (14907/31250)⟩, ⟨248, true, (481919/1000000)⟩, ⟨239, true, (434699/1000000)⟩, ⟨237, true, (158439/500000)⟩, ⟨235, true, (5171/10000)⟩, ⟨234, true, (441747/1000000)⟩, ⟨56, true, (409387/1000000)⟩, ⟨28, true, (216611/500000)⟩, ⟨25, true, (473619/1000000)⟩, ⟨25, false, (129789/200000)⟩, ⟨24, true, (503177/1000000)⟩, ⟨24, false, (661787/1000000)⟩, ⟨23, true, (4197/12500)⟩, ⟨679, true, (28593/250000)⟩, ⟨279, true, (47881/250000)⟩, ⟨79, true, (63597/500000)⟩, ⟨49, true, (175501/1000000)⟩, ⟨479, true, (30967/250000)⟩, ⟨37, true, (108291/500000)⟩, ⟨137, true, (200119/1000000)⟩, ⟨147, true, (134809/1000000)⟩, ⟨68, true, (95231/500000)⟩, ⟨357, true, (228447/1000000)⟩, ⟨689, true, (282847/1000000)⟩, ⟨568, true, (184643/500000)⟩, ⟨468, true, (295919/1000000)⟩, ⟨136, true, (151273/1000000)⟩, ⟨346, true, (255747/1000000)⟩, ⟨15, true, (128647/1000000)⟩, ⟨139, true, (107357/500000)⟩, ⟨14, true, (1439/10000)⟩, ⟨138, true, (202031/1000000)⟩, ⟨358, true, (56529/500000)⟩, ⟨26, true, (468/3125)⟩, ⟨18, true, (143667/1000000)⟩, ⟨13, true, (80391/500000)⟩, ⟨156, true, (122089/250000)⟩, ⟨125, true, (567789/1000000)⟩, ⟨46, true, (20717/50000)⟩, ⟨127, true, (142389/500000)⟩, ⟨27, true, (49709/200000)⟩, ⟨579, true, (27261/200000)⟩, ⟨347, true, (244327/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨346, false, (354731/1000000)⟩, ⟨567, true, (110683/1000000)⟩, ⟨278, false, (240869/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 33, 34, 38, 39, 40, 41, 42, 44, 45, 53, 54, 55, 57, 63, 67, 70, 72, 74, 76, 77, 78, 79, 83, 85, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 114, [47, 24, 25], ⟨134, true, (115851/200000)⟩⟩, ⟨.polynomial 115, [51, 47, 19], ⟨569, true, (4517/12500)⟩⟩, ⟨.polynomial 116, [0, 73], ⟨59, true, (9629/62500)⟩⟩, ⟨.polynomial 73, [9, 54], ⟨478, true, (254979/1000000)⟩⟩, ⟨.polynomial 74, [5, 68], ⟨247, true, (168361/1000000)⟩⟩, ⟨.polynomial 75, [15], ⟨123, true, (441747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [80, 98, 104, 44, 105, 15], ⟨356, true, (303407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [81, 99, 105, 45, 30, 15], ⟨367, true, (133909/1000000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (133909/1000000)⟩, ⟨356, true, (303407/1000000)⟩, ⟨123, true, (441747/1000000)⟩, ⟨247, true, (168361/1000000)⟩, ⟨478, true, (254979/1000000)⟩, ⟨59, true, (9629/62500)⟩, ⟨569, true, (4517/12500)⟩, ⟨134, true, (115851/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [82, 100, 106, 46, 105, 15], ⟨369, true, (38383/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,8, true⟩, [83, 101, 107, 47, 48, 11, 45], ⟨168, true, (269123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [84, 102, 108, 48, 104, 97, 44], ⟨169, true, (166379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [85, 103, 109, 49, 31, 30, 91], ⟨679, true, (63157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, true⟩, [28, 7, 107, 57, 25, 108], ⟨57, true, (66741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [29, 8, 108, 58, 46, 55, 92], ⟨157, true, (48761/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [30, 9, 109, 59, 11, 17, 90], ⟨579, true, (38651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [29, 103, 2, 60, 58, 104, 67], ⟨467, true, (164681/1000000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (164681/1000000)⟩, ⟨579, true, (38651/250000)⟩, ⟨157, true, (48761/250000)⟩, ⟨57, true, (66741/500000)⟩, ⟨679, true, (63157/500000)⟩, ⟨169, true, (166379/1000000)⟩, ⟨168, true, (269123/1000000)⟩, ⟨369, true, (38383/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [30, 104, 3, 61, 110, 103, 91], ⟨179, true, (112813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [84, 49, 106, 109, 118, 57, 52], ⟨16, true, (112863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [85, 50, 107, 110, 118, 115, 39], ⟨69, true, (52037/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [86, 51, 108, 111, 107, 46, 97], ⟨567, true, (28917/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [84, 50, 105, 109, 35, 32], ⟨26, true, (39059/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [85, 51, 106, 110, 112, 25], ⟨256, true, (131243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [86, 52, 107, 111, 112, 24], ⟨126, true, (198451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [87, 53, 108, 112, 28, 23], ⟨269, true, (83897/500000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (83897/500000)⟩, ⟨126, true, (198451/1000000)⟩, ⟨256, true, (131243/1000000)⟩, ⟨26, true, (39059/250000)⟩, ⟨567, true, (28917/250000)⟩, ⟨69, true, (52037/250000)⟩, ⟨16, true, (112863/1000000)⟩, ⟨179, true, (112813/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [88, 54, 109, 113, 90, 108, 61], ⟨356, false, (390609/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,1, true⟩, [89, 55, 110, 114, 90, 24, 61], ⟨136, false, (59973/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [89, 12, 70, 114, 36, 110, 25], ⟨347, true, (258241/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [87, 55, 3, 112, 90, 83, 102], ⟨156, false, (344389/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [85, 13, 108, 55, 45, 41, 128], ⟨27, true, (265791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [86, 14, 109, 56, 69, 62, 123], ⟨17, true, (114321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,6, false⟩, [87, 15, 110, 57, 128, 41, 11], ⟨67, true, (179137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [88, 16, 111, 58, 25, 73, 118], ⟨127, true, (19003/62500)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (19003/62500)⟩, ⟨67, true, (179137/1000000)⟩, ⟨17, true, (114321/1000000)⟩, ⟨27, true, (265791/1000000)⟩, ⟨156, false, (344389/500000)⟩, ⟨347, true, (258241/1000000)⟩, ⟨136, false, (59973/250000)⟩, ⟨356, false, (390609/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨127, true, (19003/62500)⟩, ⟨67, true, (179137/1000000)⟩, ⟨17, true, (114321/1000000)⟩, ⟨27, true, (265791/1000000)⟩, ⟨156, false, (344389/500000)⟩, ⟨347, true, (258241/1000000)⟩, ⟨136, false, (59973/250000)⟩, ⟨356, false, (390609/1000000)⟩, ⟨269, true, (83897/500000)⟩, ⟨126, true, (198451/1000000)⟩, ⟨256, true, (131243/1000000)⟩, ⟨26, true, (39059/250000)⟩, ⟨567, true, (28917/250000)⟩, ⟨69, true, (52037/250000)⟩, ⟨16, true, (112863/1000000)⟩, ⟨179, true, (112813/1000000)⟩, ⟨467, true, (164681/1000000)⟩, ⟨579, true, (38651/250000)⟩, ⟨157, true, (48761/250000)⟩, ⟨57, true, (66741/500000)⟩, ⟨679, true, (63157/500000)⟩, ⟨169, true, (166379/1000000)⟩, ⟨168, true, (269123/1000000)⟩, ⟨369, true, (38383/200000)⟩, ⟨367, true, (133909/1000000)⟩, ⟨356, true, (303407/1000000)⟩, ⟨247, true, (168361/1000000)⟩, ⟨478, true, (254979/1000000)⟩, ⟨59, true, (9629/62500)⟩, ⟨278, true, (46239/125000)⟩, ⟨234, true, (441747/1000000)⟩, ⟨25, false, (129789/200000)⟩, ⟨24, false, (661787/1000000)⟩, ⟨279, true, (47881/250000)⟩, ⟨479, true, (30967/250000)⟩, ⟨137, true, (200119/1000000)⟩, ⟨68, true, (95231/500000)⟩, ⟨357, true, (228447/1000000)⟩, ⟨689, true, (282847/1000000)⟩, ⟨568, true, (184643/500000)⟩, ⟨136, true, (151273/1000000)⟩, ⟨15, true, (128647/1000000)⟩, ⟨358, true, (56529/500000)⟩, ⟨156, true, (122089/250000)⟩, ⟨568, false, (230069/500000)⟩, ⟨346, false, (354731/1000000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨69, false, (42873127397/100000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨29, false, (88287934263/200000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨29, true, (11894414511/62500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 42, 46, 48, 51, 54, 56, 58, 59, 60, 61, 63, 65, 69, 73, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [51, 17, 74, 37, 40, 43, 21], ⟨167, true, (10253/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,9, false⟩, [5, 0, 13, 19, 65, 89, 63], ⟨79, false, (320811/1000000)⟩⟩, ⟨.polynomial 0, [13, 94, 88], ⟨23, true, (85559/250000)⟩⟩, ⟨.polynomial 0, [71, 14, 95], ⟨236, false, (121253/1000000)⟩⟩, ⟨.polynomial 76, [7, 93, 30], ⟨24, true, (32947/62500)⟩⟩, ⟨.polynomial 77, [8, 24, 87], ⟨25, true, (492273/1000000)⟩⟩, ⟨.polynomial 78, [17, 42, 85], ⟨28, true, (219849/500000)⟩⟩, ⟨.polynomial 80, [96, 8, 23], ⟨46, true, (218409/500000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (218409/500000)⟩, ⟨28, true, (219849/500000)⟩, ⟨25, true, (492273/1000000)⟩, ⟨24, true, (32947/62500)⟩, ⟨236, false, (121253/1000000)⟩, ⟨23, true, (85559/250000)⟩, ⟨79, false, (320811/1000000)⟩, ⟨167, true, (10253/50000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [97, 95, 35], ⟨48, true, (440979/1000000)⟩⟩, ⟨.polynomial 2, [95, 19, 34], ⟨235, true, (10553/20000)⟩⟩, ⟨.polynomial 82, [96, 19, 50], ⟨123, true, (110681/250000)⟩⟩, ⟨.polynomial 83, [97, 91, 35], ⟨237, true, (319909/1000000)⟩⟩, ⟨.polynomial 84, [98, 20, 35], ⟨239, true, (452709/1000000)⟩⟩, ⟨.polynomial 117, [39, 46, 47], ⟨249, true, (483753/1000000)⟩⟩, ⟨.polynomial 85, [96, 14, 32], ⟨125, true, (148023/250000)⟩⟩, ⟨.polynomial 86, [25, 94, 54], ⟨258, true, (593529/1000000)⟩⟩]
def state29 : List Endpoint := [⟨258, true, (593529/1000000)⟩, ⟨125, true, (148023/250000)⟩, ⟨249, true, (483753/1000000)⟩, ⟨239, true, (452709/1000000)⟩, ⟨237, true, (319909/1000000)⟩, ⟨123, true, (110681/250000)⟩, ⟨235, true, (10553/20000)⟩, ⟨48, true, (440979/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 87, [25, 95, 38], ⟨128, true, (280287/500000)⟩⟩, ⟨.polynomial 4, [96, 25, 55], ⟨289, true, (543641/1000000)⟩⟩, ⟨.polynomial 89, [34, 52, 38], ⟨469, true, (414863/1000000)⟩⟩, ⟨.polynomial 90, [37, 31, 18], ⟨156, true, (128943/250000)⟩⟩, ⟨.polynomial 91, [32, 37, 40], ⟨569, true, (198293/500000)⟩⟩, ⟨.polynomial 6, [18, 62, 116, 114, 52], ⟨13, true, (166957/1000000)⟩⟩, ⟨.polynomial 118, [16, 111, 25, 112, 54], ⟨57, true, (35187/250000)⟩⟩, ⟨.polynomial 119, [18, 51, 117, 113, 54], ⟨49, true, (2772/15625)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (2772/15625)⟩, ⟨57, true, (35187/250000)⟩, ⟨13, true, (166957/1000000)⟩, ⟨569, true, (198293/500000)⟩, ⟨156, true, (128943/250000)⟩, ⟨469, true, (414863/1000000)⟩, ⟨289, true, (543641/1000000)⟩, ⟨128, true, (280287/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 120, [19, 112, 119, 0, 91], ⟨14, true, (9277/62500)⟩⟩, ⟨.polynomial 93, [19, 113, 120, 53, 92], ⟨15, true, (68083/500000)⟩⟩, ⟨.polynomial 121, [23, 107, 121, 13, 85], ⟨29, true, (48093/250000)⟩⟩, ⟨.polynomial 9, [22, 106, 20, 110, 85], ⟨26, true, (40329/250000)⟩⟩, ⟨.polynomial 9, [23, 107, 21, 111, 77], ⟨248, true, (60923/125000)⟩⟩, ⟨.polynomial 94, [114, 108, 112, 13, 87], ⟨256, true, (1659/12500)⟩⟩, ⟨.polynomial 10, [114, 109, 113, 13, 88], ⟨126, true, (12519/62500)⟩⟩, ⟨.polynomial 11, [114, 13, 17, 110, 89], ⟨269, true, (85709/500000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (85709/500000)⟩, ⟨126, true, (12519/62500)⟩, ⟨256, true, (1659/12500)⟩, ⟨248, true, (60923/125000)⟩, ⟨26, true, (40329/250000)⟩, ⟨29, true, (48093/250000)⟩, ⟨15, true, (68083/500000)⟩, ⟨14, true, (9277/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨269, true, (85709/500000)⟩, ⟨126, true, (12519/62500)⟩, ⟨256, true, (1659/12500)⟩, ⟨248, true, (60923/125000)⟩, ⟨26, true, (40329/250000)⟩, ⟨29, true, (48093/250000)⟩, ⟨15, true, (68083/500000)⟩, ⟨14, true, (9277/62500)⟩, ⟨57, true, (35187/250000)⟩, ⟨13, true, (166957/1000000)⟩, ⟨569, true, (198293/500000)⟩, ⟨156, true, (128943/250000)⟩, ⟨469, true, (414863/1000000)⟩, ⟨289, true, (543641/1000000)⟩, ⟨128, true, (280287/500000)⟩, ⟨258, true, (593529/1000000)⟩, ⟨125, true, (148023/250000)⟩, ⟨239, true, (452709/1000000)⟩, ⟨237, true, (319909/1000000)⟩, ⟨123, true, (110681/250000)⟩, ⟨235, true, (10553/20000)⟩, ⟨48, true, (440979/1000000)⟩, ⟨46, true, (218409/500000)⟩, ⟨25, true, (492273/1000000)⟩, ⟨24, true, (32947/62500)⟩, ⟨236, false, (121253/1000000)⟩, ⟨23, true, (85559/250000)⟩, ⟨79, false, (320811/1000000)⟩, ⟨67, true, (179137/1000000)⟩, ⟨17, true, (114321/1000000)⟩, ⟨27, true, (265791/1000000)⟩, ⟨347, true, (258241/1000000)⟩, ⟨136, false, (59973/250000)⟩, ⟨356, false, (390609/1000000)⟩, ⟨567, true, (28917/250000)⟩, ⟨69, true, (52037/250000)⟩, ⟨16, true, (112863/1000000)⟩, ⟨179, true, (112813/1000000)⟩, ⟨467, true, (164681/1000000)⟩, ⟨579, true, (38651/250000)⟩, ⟨679, true, (63157/500000)⟩, ⟨59, true, (9629/62500)⟩, ⟨278, true, (46239/125000)⟩, ⟨234, true, (441747/1000000)⟩, ⟨24, false, (661787/1000000)⟩, ⟨137, true, (200119/1000000)⟩, ⟨568, true, (184643/500000)⟩, ⟨358, true, (56529/500000)⟩, ⟨568, false, (230069/500000)⟩, ⟨346, false, (354731/1000000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨15, false, (362222171687/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 34, 35, 37, 38, 39, 44, 45, 46, 47, 48, 49, 52, 60, 61, 62, 64, 67, 71, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [94, 88, 93, 20, 70], ⟨356, true, (61211/200000)⟩⟩, ⟨.polynomial 95, [10, 89, 94, 20, 71], ⟨136, true, (153041/1000000)⟩⟩, ⟨.polynomial 15, [28, 47, 11, 20, 65], ⟨37, true, (219371/1000000)⟩⟩, ⟨.polynomial 17, [96, 20, 95, 91, 73], ⟨369, true, (49109/250000)⟩⟩, ⟨.polynomial 21, [98, 81, 97, 51, 37], ⟨38, true, (9579/50000)⟩⟩, ⟨.polynomial 22, [85, 82, 84, 4, 54], ⟨358, true, (114197/1000000)⟩⟩, ⟨.polynomial 96, [84, 83, 0, 4, 39], ⟨138, true, (51393/250000)⟩⟩, ⟨.polynomial 26, [16, 78, 96, 85, 76], ⟨139, true, (2163/10000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (2163/10000)⟩, ⟨138, true, (51393/250000)⟩, ⟨358, true, (114197/1000000)⟩, ⟨38, true, (9579/50000)⟩, ⟨369, true, (49109/250000)⟩, ⟨37, true, (219371/1000000)⟩, ⟨136, true, (153041/1000000)⟩, ⟨356, true, (61211/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 99, [101, 93, 30, 96, 61], ⟨346, true, (133539/500000)⟩⟩, ⟨.polynomial 28, [102, 10, 45, 97, 62], ⟨136, true, (31573/200000)⟩⟩, ⟨.polynomial 100, [103, 92, 38, 98, 63], ⟨367, true, (68591/500000)⟩⟩, ⟨.polynomial 122, [15, 88, 104, 92, 36], ⟨68, true, (97529/500000)⟩⟩, ⟨.polynomial 101, [34, 93, 0, 97, 65], ⟨468, true, (12741/40000)⟩⟩, ⟨.polynomial 101, [66, 65, 1, 98, 94], ⟨46, false, (8464/15625)⟩⟩, ⟨.polynomial 101, [67, 66, 36, 95, 99], ⟨68, false, (9373/31250)⟩⟩, ⟨.polynomial 123, [3, 15, 50, 96, 68], ⟨689, true, (71541/250000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (71541/250000)⟩, ⟨68, false, (9373/31250)⟩, ⟨46, false, (8464/15625)⟩, ⟨468, true, (12741/40000)⟩, ⟨68, true, (97529/500000)⟩, ⟨367, true, (68591/500000)⟩, ⟨136, true, (31573/200000)⟩, ⟨346, true, (133539/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 102, [101, 0, 97, 28, 68], ⟨269, true, (87771/500000)⟩⟩, ⟨.polynomial 124, [96, 63, 94, 90, 69], ⟨358, true, (1447/12500)⟩⟩, ⟨.polynomial 31, [105, 13, 91, 44, 21, 112, 78], ⟨34, true, (114191/200000)⟩⟩, ⟨.polynomial 33, [21, 14, 100, 113, 34, 112, 89], ⟨568, true, (195611/500000)⟩⟩, ⟨.polynomial 103, [21, 15, 101, 29, 34, 113, 90], ⟨168, true, (143101/500000)⟩⟩, ⟨.polynomial 34, [103, 16, 63, 114, 102, 18, 91], ⟨678, true, (49003/250000)⟩⟩, ⟨.polynomial 35, [103, 114, 35, 115, 5, 17, 92], ⟨689, true, (155017/500000)⟩⟩, ⟨.polynomial 36, [43, 113, 107, 4, 41, 114, 67], ⟨357, true, (240527/1000000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (240527/1000000)⟩, ⟨689, true, (155017/500000)⟩, ⟨678, true, (49003/250000)⟩, ⟨168, true, (143101/500000)⟩, ⟨568, true, (195611/500000)⟩, ⟨34, true, (114191/200000)⟩, ⟨358, true, (1447/12500)⟩, ⟨269, true, (87771/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 125, [108, 45, 66, 115, 39, 114, 68], ⟨578, true, (30623/125000)⟩⟩, ⟨.polynomial 39, [118, 28, 102, 49, 20, 110, 90], ⟨68, true, (10093/50000)⟩⟩, ⟨.polynomial 42, [63, 46, 102, 42, 18, 110, 85], ⟨137, true, (13013/62500)⟩⟩, ⟨.polynomial 104, [36, 109, 0, 31, 56, 115, 78], ⟨37, true, (29477/125000)⟩⟩, ⟨.polynomial 105, [119, 110, 78, 58, 50, 112, 96], ⟨247, true, (84947/500000)⟩⟩, ⟨.polynomial 51, [39, 119, 64, 103, 70, 67, 97], ⟨479, true, (139067/1000000)⟩⟩, ⟨.polynomial 126, [37, 64, 59, 80, 120, 41, 98], ⟨147, true, (28429/200000)⟩⟩, ⟨.polynomial 107, [51, 68, 47, 107, 50, 70, 87], ⟨279, true, (105137/500000)⟩⟩]
def state35 : List Endpoint := [⟨279, true, (105137/500000)⟩, ⟨147, true, (28429/200000)⟩, ⟨479, true, (139067/1000000)⟩, ⟨247, true, (84947/500000)⟩, ⟨37, true, (29477/125000)⟩, ⟨137, true, (13013/62500)⟩, ⟨68, true, (10093/50000)⟩, ⟨578, true, (30623/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨279, true, (105137/500000)⟩, ⟨147, true, (28429/200000)⟩, ⟨479, true, (139067/1000000)⟩, ⟨247, true, (84947/500000)⟩, ⟨37, true, (29477/125000)⟩, ⟨137, true, (13013/62500)⟩, ⟨68, true, (10093/50000)⟩, ⟨578, true, (30623/125000)⟩, ⟨357, true, (240527/1000000)⟩, ⟨689, true, (155017/500000)⟩, ⟨678, true, (49003/250000)⟩, ⟨168, true, (143101/500000)⟩, ⟨568, true, (195611/500000)⟩, ⟨358, true, (1447/12500)⟩, ⟨269, true, (87771/500000)⟩, ⟨68, false, (9373/31250)⟩, ⟨46, false, (8464/15625)⟩, ⟨468, true, (12741/40000)⟩, ⟨367, true, (68591/500000)⟩, ⟨136, true, (31573/200000)⟩, ⟨346, true, (133539/500000)⟩, ⟨139, true, (2163/10000)⟩, ⟨138, true, (51393/250000)⟩, ⟨369, true, (49109/250000)⟩, ⟨356, true, (61211/200000)⟩, ⟨126, true, (12519/62500)⟩, ⟨256, true, (1659/12500)⟩, ⟨26, true, (40329/250000)⟩, ⟨29, true, (48093/250000)⟩, ⟨15, true, (68083/500000)⟩, ⟨14, true, (9277/62500)⟩, ⟨57, true, (35187/250000)⟩, ⟨13, true, (166957/1000000)⟩, ⟨569, true, (198293/500000)⟩, ⟨156, true, (128943/250000)⟩, ⟨125, true, (148023/250000)⟩, ⟨46, true, (218409/500000)⟩, ⟨25, true, (492273/1000000)⟩, ⟨24, true, (32947/62500)⟩, ⟨79, false, (320811/1000000)⟩, ⟨67, true, (179137/1000000)⟩, ⟨27, true, (265791/1000000)⟩, ⟨347, true, (258241/1000000)⟩, ⟨136, false, (59973/250000)⟩, ⟨467, true, (164681/1000000)⟩, ⟨579, true, (38651/250000)⟩, ⟨679, true, (63157/500000)⟩, ⟨234, true, (441747/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 28, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 48, 54, 55, 56, 59, 60, 62, 63, 64, 70, 71, 72, 75, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 127, [68, 38, 47], ⟨34, true, (59841/100000)⟩⟩, ⟨.polynomial 53, [28, 91, 86], ⟨23, true, (86829/250000)⟩⟩, ⟨.polynomial 54, [54, 18, 84], ⟨24, false, (126637/200000)⟩⟩, ⟨.polynomial 109, [44, 90, 6], ⟨24, true, (105737/200000)⟩⟩, ⟨.polynomial 109, [1, 91, 7], ⟨27, false, (370291/1000000)⟩⟩, ⟨.polynomial 110, [57, 72, 31], ⟨25, false, (638617/1000000)⟩⟩, ⟨.polynomial 110, [43, 58, 32], ⟨56, true, (55063/125000)⟩⟩, ⟨.polynomial 111, [48, 38, 88], ⟨25, true, (499539/1000000)⟩⟩]
def state36 : List Endpoint := [⟨25, true, (499539/1000000)⟩, ⟨56, true, (55063/125000)⟩, ⟨25, false, (638617/1000000)⟩, ⟨27, false, (370291/1000000)⟩, ⟨24, true, (105737/200000)⟩, ⟨24, false, (126637/200000)⟩, ⟨23, true, (86829/250000)⟩, ⟨34, true, (59841/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [35, 14, 86], ⟨28, true, (28511/62500)⟩⟩, ⟨.polynomial 128, [99, 74, 52], ⟨13, false, (176253/500000)⟩⟩, ⟨.polynomial 129, [26, 97, 54], ⟨67, false, (56803/200000)⟩⟩, ⟨.polynomial 130, [47, 26, 28], ⟨48, true, (455407/1000000)⟩⟩, ⟨.polynomial 56, [97, 94, 32], ⟨234, true, (226539/500000)⟩⟩, ⟨.polynomial 57, [98, 39, 37], ⟨235, true, (21271/40000)⟩⟩, ⟨.polynomial 59, [99, 93, 32], ⟨237, true, (161591/500000)⟩⟩, ⟨.polynomial 60, [100, 29, 38], ⟨239, true, (232489/500000)⟩⟩]
def state37 : List Endpoint := [⟨239, true, (232489/500000)⟩, ⟨237, true, (161591/500000)⟩, ⟨235, true, (21271/40000)⟩, ⟨234, true, (226539/500000)⟩, ⟨48, true, (455407/1000000)⟩, ⟨67, false, (56803/200000)⟩, ⟨13, false, (176253/500000)⟩, ⟨28, true, (28511/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 113, [19, 16, 18], ⟨249, true, (103847/200000)⟩⟩, ⟨.polynomial 63, [43, 95, 29], ⟨258, true, (308471/500000)⟩⟩, ⟨.polynomial 64, [99, 18, 63], ⟨259, true, (228939/500000)⟩⟩, ⟨.polynomial 65, [44, 97, 30], ⟨128, true, (289753/500000)⟩⟩, ⟨.polynomial 66, [99, 98, 30], ⟨278, true, (95503/250000)⟩⟩, ⟨.polynomial 67, [99, 35, 30], ⟨289, true, (36161/62500)⟩⟩, ⟨.polynomial 114, [64, 27, 23], ⟨134, true, (304297/500000)⟩⟩, ⟨.polynomial 131, [67, 25, 69], ⟨469, true, (215031/500000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (215031/500000)⟩, ⟨134, true, (304297/500000)⟩, ⟨289, true, (36161/62500)⟩, ⟨278, true, (95503/250000)⟩, ⟨128, true, (289753/500000)⟩, ⟨259, true, (228939/500000)⟩, ⟨258, true, (308471/500000)⟩, ⟨249, true, (103847/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 70, [5, 18], ⟨59, true, (172043/1000000)⟩⟩, ⟨.polynomial 132, [25, 20], ⟨79, true, (67081/500000)⟩⟩, ⟨.polynomial 133, [15, 65], ⟨69, false, (206887/500000)⟩⟩, ⟨.polynomial 134, [3, 43], ⟨49, true, (6323/31250)⟩⟩, ⟨.polynomial 74, [7, 89], ⟨247, true, (43467/250000)⟩⟩, ⟨.polynomial 75, [16], ⟨123, true, (226539/500000)⟩⟩, ⟨.polynomial 135, [20], ⟨15, false, (176253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [99, 116, 121, 58, 122, 17], ⟨356, true, (307091/1000000)⟩⟩]
def state39 : List Endpoint := [⟨356, true, (307091/1000000)⟩, ⟨15, false, (176253/500000)⟩, ⟨123, true, (226539/500000)⟩, ⟨247, true, (43467/250000)⟩, ⟨49, true, (6323/31250)⟩, ⟨69, false, (206887/500000)⟩, ⟨79, true, (67081/500000)⟩, ⟨59, true, (172043/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [100, 117, 122, 59, 36, 17], ⟨367, true, (140319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [101, 118, 123, 60, 122, 17], ⟨369, true, (39903/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, true⟩, [102, 119, 124, 61, 120, 114, 55], ⟨169, true, (85433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [103, 120, 125, 62, 9, 35, 109], ⟨679, true, (13277/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, true⟩, [33, 7, 123, 77, 28, 124], ⟨57, true, (148173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [34, 8, 124, 78, 66, 72, 110], ⟨157, true, (51303/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [32, 119, 1, 79, 37, 25, 115], ⟨347, true, (136441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [33, 120, 2, 80, 75, 121, 88], ⟨467, true, (170921/1000000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (170921/1000000)⟩, ⟨347, true, (136441/500000)⟩, ⟨157, true, (51303/250000)⟩, ⟨57, true, (148173/1000000)⟩, ⟨679, true, (13277/100000)⟩, ⟨169, true, (85433/500000)⟩, ⟨369, true, (39903/200000)⟩, ⟨367, true, (140319/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨467, true, (170921/1000000)⟩, ⟨347, true, (136441/500000)⟩, ⟨157, true, (51303/250000)⟩, ⟨57, true, (148173/1000000)⟩, ⟨679, true, (13277/100000)⟩, ⟨169, true, (85433/500000)⟩, ⟨369, true, (39903/200000)⟩, ⟨367, true, (140319/1000000)⟩, ⟨356, true, (307091/1000000)⟩, ⟨15, false, (176253/500000)⟩, ⟨123, true, (226539/500000)⟩, ⟨247, true, (43467/250000)⟩, ⟨49, true, (6323/31250)⟩, ⟨69, false, (206887/500000)⟩, ⟨59, true, (172043/1000000)⟩, ⟨134, true, (304297/500000)⟩, ⟨289, true, (36161/62500)⟩, ⟨278, true, (95503/250000)⟩, ⟨128, true, (289753/500000)⟩, ⟨258, true, (308471/500000)⟩, ⟨249, true, (103847/200000)⟩, ⟨234, true, (226539/500000)⟩, ⟨48, true, (455407/1000000)⟩, ⟨28, true, (28511/62500)⟩, ⟨25, true, (499539/1000000)⟩, ⟨56, true, (55063/125000)⟩, ⟨25, false, (638617/1000000)⟩, ⟨24, true, (105737/200000)⟩, ⟨24, false, (126637/200000)⟩, ⟨23, true, (86829/250000)⟩, ⟨279, true, (105137/500000)⟩, ⟨479, true, (139067/1000000)⟩, ⟨37, true, (29477/125000)⟩, ⟨137, true, (13013/62500)⟩, ⟨68, true, (10093/50000)⟩, ⟨578, true, (30623/125000)⟩, ⟨357, true, (240527/1000000)⟩, ⟨689, true, (155017/500000)⟩, ⟨168, true, (143101/500000)⟩, ⟨568, true, (195611/500000)⟩, ⟨358, true, (1447/12500)⟩, ⟨46, false, (8464/15625)⟩, ⟨468, true, (12741/40000)⟩, ⟨136, true, (31573/200000)⟩, ⟨346, true, (133539/500000)⟩, ⟨138, true, (51393/250000)⟩, ⟨29, true, (48093/250000)⟩, ⟨15, true, (68083/500000)⟩, ⟨14, true, (9277/62500)⟩, ⟨13, true, (166957/1000000)⟩, ⟨569, true, (198293/500000)⟩, ⟨156, true, (128943/250000)⟩, ⟨125, true, (148023/250000)⟩, ⟨67, true, (179137/1000000)⟩, ⟨27, true, (265791/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨158, false, (786165323747/1000000000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨289, false, (776509/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨235, false, (323489/500000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨59, false, (180263274783/500000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 27, 28, 31, 32, 33, 34, 36, 37, 38, 40, 42, 44, 45, 46, 47, 48, 49, 51, 52, 53, 56, 57, 59, 60, 62, 68, 69, 70, 72, 73, 74, 75, 80, 81, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [26, 88, 3, 54, 93, 87, 76], ⟨179, true, (2307/20000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,2, true⟩, [42, 1, 54, 95, 29, 60], ⟨27, false, (89091/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [43, 2, 55, 96, 16, 79, 52], ⟨579, true, (8503/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [74, 47, 92, 95, 102, 52, 51], ⟨16, true, (22931/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [75, 48, 93, 96, 50, 100, 16], ⟨69, true, (217047/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [73, 47, 90, 94, 32, 28], ⟨26, true, (82161/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [74, 48, 91, 95, 97, 25], ⟨256, true, (68313/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [75, 49, 92, 96, 97, 25], ⟨126, true, (203463/1000000)⟩⟩]
def state41 : List Endpoint := [⟨126, true, (203463/1000000)⟩, ⟨256, true, (68313/500000)⟩, ⟨26, true, (82161/500000)⟩, ⟨69, true, (217047/1000000)⟩, ⟨16, true, (22931/200000)⟩, ⟨579, true, (8503/50000)⟩, ⟨27, false, (89091/250000)⟩, ⟨179, true, (2307/20000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [76, 50, 93, 97, 28, 24], ⟨269, true, (183167/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [77, 51, 94, 98, 79, 93, 49], ⟨356, false, (195079/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,1, true⟩, [78, 52, 95, 99, 79, 25, 55], ⟨136, false, (117203/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [79, 53, 96, 100, 99, 90, 46], ⟨567, true, (59179/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [76, 49, 3, 97, 79, 72, 88], ⟨156, false, (688543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [74, 10, 94, 49, 42, 37, 59], ⟨27, true, (277253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [75, 11, 95, 50, 63, 61, 107], ⟨17, true, (29661/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,6, false⟩, [76, 12, 96, 51, 112, 40, 10], ⟨67, true, (47267/250000)⟩⟩]
def state42 : List Endpoint := [⟨67, true, (47267/250000)⟩, ⟨17, true, (29661/250000)⟩, ⟨27, true, (277253/1000000)⟩, ⟨156, false, (688543/1000000)⟩, ⟨567, true, (59179/500000)⟩, ⟨136, false, (117203/500000)⟩, ⟨356, false, (195079/500000)⟩, ⟨269, true, (183167/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [77, 13, 97, 52, 26, 68, 103], ⟨127, true, (6331/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [78, 14, 98, 53, 60, 68, 22], ⟨167, true, (42829/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,9, false⟩, [5, 0, 6, 20, 91, 111, 31], ⟨79, false, (310101/1000000)⟩⟩, ⟨.polynomial 136, [17, 0], ⟨29, false, (428147/1000000)⟩⟩, ⟨.polynomial 0, [14, 117, 112], ⟨23, true, (175161/500000)⟩⟩, ⟨.polynomial 0, [96, 15, 118], ⟨236, false, (113167/1000000)⟩⟩, ⟨.polynomial 76, [8, 116, 33], ⟨24, true, (544121/1000000)⟩⟩, ⟨.polynomial 77, [9, 26, 111], ⟨25, true, (259213/500000)⟩⟩]
def state43 : List Endpoint := [⟨25, true, (259213/500000)⟩, ⟨24, true, (544121/1000000)⟩, ⟨236, false, (113167/1000000)⟩, ⟨23, true, (175161/500000)⟩, ⟨29, false, (428147/1000000)⟩, ⟨79, false, (310101/1000000)⟩, ⟨167, true, (42829/200000)⟩, ⟨127, true, (6331/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨25, true, (259213/500000)⟩, ⟨24, true, (544121/1000000)⟩, ⟨236, false, (113167/1000000)⟩, ⟨23, true, (175161/500000)⟩, ⟨29, false, (428147/1000000)⟩, ⟨79, false, (310101/1000000)⟩, ⟨167, true, (42829/200000)⟩, ⟨127, true, (6331/20000)⟩, ⟨67, true, (47267/250000)⟩, ⟨17, true, (29661/250000)⟩, ⟨27, true, (277253/1000000)⟩, ⟨567, true, (59179/500000)⟩, ⟨136, false, (117203/500000)⟩, ⟨356, false, (195079/500000)⟩, ⟨269, true, (183167/1000000)⟩, ⟨126, true, (203463/1000000)⟩, ⟨256, true, (68313/500000)⟩, ⟨26, true, (82161/500000)⟩, ⟨69, true, (217047/1000000)⟩, ⟨16, true, (22931/200000)⟩, ⟨579, true, (8503/50000)⟩, ⟨27, false, (89091/250000)⟩, ⟨179, true, (2307/20000)⟩, ⟨467, true, (170921/1000000)⟩, ⟨347, true, (136441/500000)⟩, ⟨157, true, (51303/250000)⟩, ⟨57, true, (148173/1000000)⟩, ⟨679, true, (13277/100000)⟩, ⟨369, true, (39903/200000)⟩, ⟨367, true, (140319/1000000)⟩, ⟨356, true, (307091/1000000)⟩, ⟨15, false, (176253/500000)⟩, ⟨247, true, (43467/250000)⟩, ⟨49, true, (6323/31250)⟩, ⟨69, false, (206887/500000)⟩, ⟨59, true, (172043/1000000)⟩, ⟨278, true, (95503/250000)⟩, ⟨234, true, (226539/500000)⟩, ⟨48, true, (455407/1000000)⟩, ⟨25, false, (638617/1000000)⟩, ⟨24, false, (126637/200000)⟩, ⟨279, true, (105137/500000)⟩, ⟨479, true, (139067/1000000)⟩, ⟨37, true, (29477/125000)⟩, ⟨137, true, (13013/62500)⟩, ⟨68, true, (10093/50000)⟩, ⟨689, true, (155017/500000)⟩, ⟨168, true, (143101/500000)⟩, ⟨568, true, (195611/500000)⟩, ⟨358, true, (1447/12500)⟩, ⟨136, true, (31573/200000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (33775155407/50000000000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (319973086571/500000000000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 41, 45, 46, 50, 52, 54, 55, 56, 57, 58, 61, 62, 63, 64, 67, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 78, [17, 45, 77], ⟨28, true, (229591/500000)⟩⟩, ⟨.polynomial 79, [44, 87, 25], ⟨34, true, (300849/500000)⟩⟩, ⟨.polynomial 80, [88, 10, 25], ⟨46, true, (452989/1000000)⟩⟩, ⟨.polynomial 137, [29, 11, 14], ⟨56, true, (455599/1000000)⟩⟩, ⟨.polynomial 2, [88, 20, 34], ⟨235, true, (536717/1000000)⟩⟩, ⟨.polynomial 82, [89, 20, 55], ⟨123, true, (56791/125000)⟩⟩, ⟨.polynomial 83, [90, 84, 35], ⟨237, true, (326319/1000000)⟩⟩, ⟨.polynomial 84, [91, 21, 35], ⟨239, true, (237841/500000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (237841/500000)⟩, ⟨237, true, (326319/1000000)⟩, ⟨123, true, (56791/125000)⟩, ⟨235, true, (536717/1000000)⟩, ⟨56, true, (455599/1000000)⟩, ⟨46, true, (452989/1000000)⟩, ⟨34, true, (300849/500000)⟩, ⟨28, true, (229591/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 117, [40, 49, 50], ⟨249, true, (523209/1000000)⟩⟩, ⟨.polynomial 85, [89, 16, 34], ⟨125, true, (307381/500000)⟩⟩, ⟨.polynomial 86, [26, 87, 58], ⟨258, true, (38803/62500)⟩⟩, ⟨.polynomial 87, [26, 88, 58], ⟨128, true, (116533/200000)⟩⟩, ⟨.polynomial 4, [89, 26, 58], ⟨289, true, (586201/1000000)⟩⟩, ⟨.polynomial 89, [36, 55, 40], ⟨469, true, (221379/500000)⟩⟩, ⟨.polynomial 90, [39, 25, 20], ⟨156, true, (107543/200000)⟩⟩, ⟨.polynomial 91, [26, 35, 42], ⟨569, true, (105297/250000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (105297/250000)⟩, ⟨156, true, (107543/200000)⟩, ⟨469, true, (221379/500000)⟩, ⟨289, true, (586201/1000000)⟩, ⟨128, true, (116533/200000)⟩, ⟨258, true, (38803/62500)⟩, ⟨125, true, (307381/500000)⟩, ⟨249, true, (523209/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 138, [19, 25, 107, 59, 37], ⟨13, true, (178173/1000000)⟩⟩, ⟨.polynomial 118, [17, 103, 27, 104, 57], ⟨57, true, (154173/1000000)⟩⟩, ⟨.polynomial 120, [19, 103, 109, 51, 22], ⟨14, true, (162141/1000000)⟩⟩, ⟨.polynomial 139, [15, 104, 54, 38, 53], ⟨15, true, (18759/125000)⟩⟩, ⟨.polynomial 121, [23, 99, 111, 12, 83], ⟨29, true, (49743/250000)⟩⟩, ⟨.polynomial 9, [22, 98, 20, 102, 83], ⟨26, true, (167399/1000000)⟩⟩, ⟨.polynomial 10, [104, 99, 103, 10, 84], ⟨126, true, (20399/100000)⟩⟩, ⟨.polynomial 11, [104, 10, 14, 100, 85], ⟨269, true, (92551/500000)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (92551/500000)⟩, ⟨126, true, (20399/100000)⟩, ⟨26, true, (167399/1000000)⟩, ⟨29, true, (49743/250000)⟩, ⟨15, true, (18759/125000)⟩, ⟨14, true, (162141/1000000)⟩, ⟨57, true, (154173/1000000)⟩, ⟨13, true, (178173/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 95, [7, 108, 113, 18, 91], ⟨136, true, (15877/100000)⟩⟩, ⟨.polynomial 15, [28, 69, 8, 18, 88], ⟨37, true, (47179/200000)⟩⟩, ⟨.polynomial 21, [116, 100, 115, 75, 39], ⟨38, true, (96223/500000)⟩⟩, ⟨.polynomial 96, [102, 101, 76, 2, 40], ⟨138, true, (208123/1000000)⟩⟩, ⟨.polynomial 26, [11, 96, 113, 103, 59], ⟨139, true, (225221/1000000)⟩⟩, ⟨.polynomial 99, [118, 110, 26, 113, 84], ⟨346, true, (27523/100000)⟩⟩, ⟨.polynomial 28, [119, 7, 49, 114, 85], ⟨136, true, (160627/1000000)⟩⟩, ⟨.polynomial 100, [120, 109, 39, 115, 86], ⟨367, true, (142189/1000000)⟩⟩]
def state47 : List Endpoint := [⟨367, true, (142189/1000000)⟩, ⟨136, true, (160627/1000000)⟩, ⟨346, true, (27523/100000)⟩, ⟨139, true, (225221/1000000)⟩, ⟨138, true, (208123/1000000)⟩, ⟨38, true, (96223/500000)⟩, ⟨37, true, (47179/200000)⟩, ⟨136, true, (15877/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨367, true, (142189/1000000)⟩, ⟨136, true, (160627/1000000)⟩, ⟨346, true, (27523/100000)⟩, ⟨139, true, (225221/1000000)⟩, ⟨138, true, (208123/1000000)⟩, ⟨38, true, (96223/500000)⟩, ⟨37, true, (47179/200000)⟩, ⟨269, true, (92551/500000)⟩, ⟨26, true, (167399/1000000)⟩, ⟨29, true, (49743/250000)⟩, ⟨15, true, (18759/125000)⟩, ⟨14, true, (162141/1000000)⟩, ⟨57, true, (154173/1000000)⟩, ⟨13, true, (178173/1000000)⟩, ⟨569, true, (105297/250000)⟩, ⟨156, true, (107543/200000)⟩, ⟨469, true, (221379/500000)⟩, ⟨289, true, (586201/1000000)⟩, ⟨258, true, (38803/62500)⟩, ⟨125, true, (307381/500000)⟩, ⟨237, true, (326319/1000000)⟩, ⟨123, true, (56791/125000)⟩, ⟨235, true, (536717/1000000)⟩, ⟨46, true, (452989/1000000)⟩, ⟨34, true, (300849/500000)⟩, ⟨25, true, (259213/500000)⟩, ⟨24, true, (544121/1000000)⟩, ⟨236, false, (113167/1000000)⟩, ⟨79, false, (310101/1000000)⟩, ⟨167, true, (42829/200000)⟩, ⟨127, true, (6331/20000)⟩, ⟨67, true, (47267/250000)⟩, ⟨17, true, (29661/250000)⟩, ⟨27, true, (277253/1000000)⟩, ⟨567, true, (59179/500000)⟩, ⟨136, false, (117203/500000)⟩, ⟨69, true, (217047/1000000)⟩, ⟨579, true, (8503/50000)⟩, ⟨179, true, (2307/20000)⟩, ⟨467, true, (170921/1000000)⟩, ⟨347, true, (136441/500000)⟩, ⟨679, true, (13277/100000)⟩, ⟨59, true, (172043/1000000)⟩, ⟨278, true, (95503/250000)⟩, ⟨234, true, (226539/500000)⟩, ⟨48, true, (455407/1000000)⟩, ⟨25, false, (638617/1000000)⟩, ⟨24, false, (126637/200000)⟩, ⟨568, true, (195611/500000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (27663972337/40000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 50, 52, 54, 55, 56, 59, 67, 68, 69, 70, 71, 72, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 122, [8, 72, 85, 74, 27], ⟨68, true, (106997/500000)⟩⟩, ⟨.polynomial 29, [86, 8, 37, 81, 54], ⟨369, true, (202721/1000000)⟩⟩, ⟨.polynomial 101, [25, 76, 1, 80, 55], ⟨468, true, (168111/500000)⟩⟩, ⟨.polynomial 101, [56, 55, 2, 81, 77], ⟨46, false, (13069/25000)⟩⟩, ⟨.polynomial 140, [35, 78, 3, 79, 57], ⟨678, true, (203181/1000000)⟩⟩, ⟨.polynomial 123, [4, 12, 41, 79, 58], ⟨689, true, (324117/1000000)⟩⟩, ⟨.polynomial 141, [84, 54, 80, 56, 58], ⟨256, true, (13801/100000)⟩⟩, ⟨.polynomial 142, [85, 2, 81, 46, 59], ⟨267, true, (46839/500000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (46839/500000)⟩, ⟨256, true, (13801/100000)⟩, ⟨689, true, (324117/1000000)⟩, ⟨678, true, (203181/1000000)⟩, ⟨46, false, (13069/25000)⟩, ⟨468, true, (168111/500000)⟩, ⟨369, true, (202721/1000000)⟩, ⟨68, true, (106997/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 102, [86, 2, 82, 24, 60], ⟨269, true, (192031/1000000)⟩⟩, ⟨.polynomial 33, [2, 14, 83, 95, 27, 94, 74], ⟨568, true, (401137/1000000)⟩⟩, ⟨.polynomial 34, [2, 15, 53, 95, 84, 16, 75], ⟨678, true, (101883/500000)⟩⟩, ⟨.polynomial 35, [85, 95, 28, 96, 2, 16, 76], ⟨689, true, (329693/1000000)⟩⟩, ⟨.polynomial 36, [34, 94, 89, 36, 32, 95, 59], ⟨357, true, (259043/1000000)⟩⟩, ⟨.polynomial 125, [90, 58, 56, 96, 31, 95, 60], ⟨578, true, (265587/1000000)⟩⟩, ⟨.polynomial 143, [29, 96, 43, 97, 48, 25, 10], ⟨157, true, (205369/1000000)⟩⟩, ⟨.polynomial 41, [26, 92, 47, 94, 97, 34, 61], ⟨147, true, (150653/1000000)⟩⟩]
def state49 : List Endpoint := [⟨147, true, (150653/1000000)⟩, ⟨157, true, (205369/1000000)⟩, ⟨578, true, (265587/1000000)⟩, ⟨357, true, (259043/1000000)⟩, ⟨689, true, (329693/1000000)⟩, ⟨678, true, (101883/500000)⟩, ⟨568, true, (401137/1000000)⟩, ⟨269, true, (192031/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 42, [54, 38, 87, 35, 19, 93, 73], ⟨137, true, (43287/200000)⟩⟩, ⟨.polynomial 104, [30, 9, 0, 25, 49, 97, 68], ⟨37, true, (252431/1000000)⟩⟩, ⟨.polynomial 51, [32, 100, 54, 87, 60, 57, 82], ⟨479, true, (151251/1000000)⟩⟩, ⟨.polynomial 144, [98, 8, 88, 93, 96, 16, 68], ⟨247, true, (44043/250000)⟩⟩, ⟨.polynomial 107, [42, 58, 39, 91, 41, 57, 75], ⟨279, true, (225563/1000000)⟩⟩, ⟨.polynomial 127, [86, 47, 65], ⟨34, true, (62671/100000)⟩⟩, ⟨.polynomial 53, [30, 107, 102], ⟨23, true, (353399/1000000)⟩⟩, ⟨.polynomial 53, [88, 31, 103], ⟨36, false, (11009/100000)⟩⟩]
def state50 : List Endpoint := [⟨36, false, (11009/100000)⟩, ⟨23, true, (353399/1000000)⟩, ⟨34, true, (62671/100000)⟩, ⟨279, true, (225563/1000000)⟩, ⟨247, true, (44043/250000)⟩, ⟨479, true, (151251/1000000)⟩, ⟨37, true, (252431/1000000)⟩, ⟨137, true, (43287/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨36, false, (11009/100000)⟩, ⟨23, true, (353399/1000000)⟩, ⟨34, true, (62671/100000)⟩, ⟨279, true, (225563/1000000)⟩, ⟨247, true, (44043/250000)⟩, ⟨479, true, (151251/1000000)⟩, ⟨37, true, (252431/1000000)⟩, ⟨137, true, (43287/200000)⟩, ⟨147, true, (150653/1000000)⟩, ⟨157, true, (205369/1000000)⟩, ⟨578, true, (265587/1000000)⟩, ⟨357, true, (259043/1000000)⟩, ⟨689, true, (329693/1000000)⟩, ⟨678, true, (101883/500000)⟩, ⟨568, true, (401137/1000000)⟩, ⟨269, true, (192031/1000000)⟩, ⟨267, true, (46839/500000)⟩, ⟨256, true, (13801/100000)⟩, ⟨46, false, (13069/25000)⟩, ⟨468, true, (168111/500000)⟩, ⟨369, true, (202721/1000000)⟩, ⟨68, true, (106997/500000)⟩, ⟨367, true, (142189/1000000)⟩, ⟨136, true, (160627/1000000)⟩, ⟨346, true, (27523/100000)⟩, ⟨138, true, (208123/1000000)⟩, ⟨26, true, (167399/1000000)⟩, ⟨29, true, (49743/250000)⟩, ⟨15, true, (18759/125000)⟩, ⟨57, true, (154173/1000000)⟩, ⟨13, true, (178173/1000000)⟩, ⟨569, true, (105297/250000)⟩, ⟨46, true, (452989/1000000)⟩, ⟨25, true, (259213/500000)⟩, ⟨79, false, (310101/1000000)⟩, ⟨127, true, (6331/20000)⟩, ⟨67, true, (47267/250000)⟩, ⟨27, true, (277253/1000000)⟩, ⟨136, false, (117203/500000)⟩, ⟨579, true, (8503/50000)⟩, ⟨467, true, (170921/1000000)⟩, ⟨347, true, (136441/500000)⟩, ⟨679, true, (13277/100000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨16, false, (51403258067/250000000000)⟩, ⟨56, false, (586847788421/1000000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 28, 32, 33, 34, 36, 37, 38, 47, 49, 52, 54, 55, 57, 59, 61, 63, 64, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 54, [47, 18, 71], ⟨24, false, (614249/1000000)⟩⟩, ⟨.polynomial 109, [38, 76, 5], ⟨24, true, (21857/40000)⟩⟩, ⟨.polynomial 109, [1, 77, 6], ⟨27, false, (345077/1000000)⟩⟩, ⟨.polynomial 110, [50, 61, 20], ⟨25, false, (633327/1000000)⟩⟩, ⟨.polynomial 110, [37, 51, 21], ⟨56, true, (471947/1000000)⟩⟩, ⟨.polynomial 111, [42, 34, 75], ⟨25, true, (262213/500000)⟩⟩, ⟨.polynomial 55, [32, 27, 74], ⟨28, true, (474393/1000000)⟩⟩, ⟨.polynomial 128, [85, 64, 45], ⟨13, false, (17351/50000)⟩⟩]
def state51 : List Endpoint := [⟨13, false, (17351/50000)⟩, ⟨28, true, (474393/1000000)⟩, ⟨25, true, (262213/500000)⟩, ⟨56, true, (471947/1000000)⟩, ⟨25, false, (633327/1000000)⟩, ⟨27, false, (345077/1000000)⟩, ⟨24, true, (21857/40000)⟩, ⟨24, false, (614249/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 145, [8, 29, 74], ⟨38, true, (24613/125000)⟩⟩, ⟨.polynomial 129, [27, 84, 49], ⟨67, false, (258839/1000000)⟩⟩, ⟨.polynomial 146, [28, 31, 56], ⟨48, false, (4251/6250)⟩⟩, ⟨.polynomial 56, [84, 82, 35], ⟨234, true, (46123/100000)⟩⟩, ⟨.polynomial 59, [85, 28, 34], ⟨237, true, (328867/1000000)⟩⟩, ⟨.polynomial 60, [86, 28, 33], ⟨239, true, (60969/125000)⟩⟩, ⟨.polynomial 113, [18, 17, 19], ⟨249, true, (276493/500000)⟩⟩, ⟨.polynomial 147, [85, 50, 24], ⟨125, true, (614919/1000000)⟩⟩]
def state52 : List Endpoint := [⟨125, true, (614919/1000000)⟩, ⟨249, true, (276493/500000)⟩, ⟨239, true, (60969/125000)⟩, ⟨237, true, (328867/1000000)⟩, ⟨234, true, (46123/100000)⟩, ⟨48, false, (4251/6250)⟩, ⟨67, false, (258839/1000000)⟩, ⟨38, true, (24613/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [33, 84, 30], ⟨258, true, (632147/1000000)⟩⟩, ⟨.polynomial 64, [87, 20, 56], ⟨259, true, (488623/1000000)⟩⟩, ⟨.polynomial 66, [34, 86, 31], ⟨278, true, (97611/250000)⟩⟩, ⟨.polynomial 67, [87, 34, 31], ⟨289, true, (153681/250000)⟩⟩, ⟨.polynomial 114, [61, 27, 28], ⟨134, true, (63997/100000)⟩⟩, ⟨.polynomial 131, [61, 26, 63], ⟨469, true, (227471/500000)⟩⟩, ⟨.polynomial 70, [4, 18], ⟨59, true, (93061/500000)⟩⟩, ⟨.polynomial 132, [26, 20], ⟨79, true, (37369/250000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (37369/250000)⟩, ⟨59, true, (93061/500000)⟩, ⟨469, true, (227471/500000)⟩, ⟨134, true, (63997/100000)⟩, ⟨289, true, (153681/250000)⟩, ⟨278, true, (97611/250000)⟩, ⟨259, true, (488623/1000000)⟩, ⟨258, true, (632147/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 133, [14, 58], ⟨69, false, (371431/1000000)⟩⟩, ⟨.polynomial 134, [3, 43], ⟨49, true, (222463/1000000)⟩⟩, ⟨.polynomial 74, [7, 80], ⟨247, true, (35541/200000)⟩⟩, ⟨.polynomial 75, [15], ⟨123, true, (46123/100000)⟩⟩, ⟨.polynomial 135, [20], ⟨15, false, (17351/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [88, 102, 107, 55, 35, 16], ⟨367, true, (145917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [89, 103, 108, 56, 107, 16], ⟨369, true, (12827/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 7,9, false⟩, [90, 104, 109, 57, 7, 34, 96], ⟨679, true, (35113/250000)⟩⟩]
def state54 : List Endpoint := [⟨679, true, (35113/250000)⟩, ⟨369, true, (12827/62500)⟩, ⟨367, true, (145917/1000000)⟩, ⟨15, false, (17351/50000)⟩, ⟨123, true, (46123/100000)⟩, ⟨247, true, (35541/200000)⟩, ⟨49, true, (222463/1000000)⟩, ⟨69, false, (371431/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨679, true, (35113/250000)⟩, ⟨369, true, (12827/62500)⟩, ⟨367, true, (145917/1000000)⟩, ⟨15, false, (17351/50000)⟩, ⟨123, true, (46123/100000)⟩, ⟨247, true, (35541/200000)⟩, ⟨49, true, (222463/1000000)⟩, ⟨69, false, (371431/1000000)⟩, ⟨59, true, (93061/500000)⟩, ⟨134, true, (63997/100000)⟩, ⟨289, true, (153681/250000)⟩, ⟨278, true, (97611/250000)⟩, ⟨258, true, (632147/1000000)⟩, ⟨125, true, (614919/1000000)⟩, ⟨249, true, (276493/500000)⟩, ⟨234, true, (46123/100000)⟩, ⟨48, false, (4251/6250)⟩, ⟨38, true, (24613/125000)⟩, ⟨28, true, (474393/1000000)⟩, ⟨25, true, (262213/500000)⟩, ⟨56, true, (471947/1000000)⟩, ⟨25, false, (633327/1000000)⟩, ⟨24, true, (21857/40000)⟩, ⟨24, false, (614249/1000000)⟩, ⟨23, true, (353399/1000000)⟩, ⟨34, true, (62671/100000)⟩, ⟨279, true, (225563/1000000)⟩, ⟨37, true, (252431/1000000)⟩, ⟨137, true, (43287/200000)⟩, ⟨578, true, (265587/1000000)⟩, ⟨357, true, (259043/1000000)⟩, ⟨678, true, (101883/500000)⟩, ⟨46, false, (13069/25000)⟩, ⟨468, true, (168111/500000)⟩, ⟨68, true, (106997/500000)⟩, ⟨136, true, (160627/1000000)⟩, ⟨346, true, (27523/100000)⟩, ⟨138, true, (208123/1000000)⟩, ⟨29, true, (49743/250000)⟩, ⟨15, true, (18759/125000)⟩, ⟨13, true, (178173/1000000)⟩, ⟨569, true, (105297/250000)⟩, ⟨46, true, (452989/1000000)⟩, ⟨67, true, (47267/250000)⟩, ⟨27, true, (277253/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨134, false, (214719/250000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨234, false, (69459234591/125000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (35281/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨39, true, (329842867277/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 20, 21, 23, 25, 26, 27, 28, 30, 31, 33, 34, 35, 38, 39, 42, 43, 45, 50, 51, 53, 55, 56, 57, 59, 60, 62, 63, 64, 68, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 0,5, true⟩, [23, 5, 75, 44, 19, 76], ⟨57, true, (79917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [24, 6, 76, 45, 40, 14, 65], ⟨157, true, (215447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [23, 72, 1, 46, 27, 17, 69], ⟨347, true, (229/800)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [24, 73, 2, 47, 45, 74, 49], ⟨467, true, (87579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [25, 74, 3, 48, 78, 73, 64], ⟨179, true, (11731/100000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,2, true⟩, [37, 1, 48, 80, 28, 54], ⟨27, false, (165991/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,1, false⟩, [38, 2, 49, 81, 46, 58, 41], ⟨137, false, (330027/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [39, 3, 50, 82, 15, 68, 48], ⟨579, true, (182587/1000000)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (182587/1000000)⟩, ⟨137, false, (330027/1000000)⟩, ⟨27, false, (165991/500000)⟩, ⟨179, true, (11731/100000)⟩, ⟨467, true, (87579/500000)⟩, ⟨347, true, (229/800)⟩, ⟨157, true, (215447/1000000)⟩, ⟨57, true, (79917/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [66, 44, 79, 81, 46, 85, 14], ⟨69, true, (112403/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [65, 42, 77, 80, 31, 27], ⟨26, true, (170321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [66, 43, 78, 81, 82, 22], ⟨256, true, (139163/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,7, true⟩, [67, 44, 79, 82, 16, 22], ⟨267, true, (47397/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [68, 45, 80, 83, 26, 22], ⟨269, true, (19483/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,1, true⟩, [69, 46, 81, 84, 70, 22, 50], ⟨136, false, (114373/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [70, 47, 82, 85, 84, 77, 43], ⟨567, true, (24359/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [65, 7, 80, 45, 39, 34, 53], ⟨27, true, (36167/125000)⟩⟩]
def state56 : List Endpoint := [⟨27, true, (36167/125000)⟩, ⟨567, true, (24359/200000)⟩, ⟨136, false, (114373/500000)⟩, ⟨269, true, (19483/100000)⟩, ⟨267, true, (47397/500000)⟩, ⟨256, true, (139163/1000000)⟩, ⟨26, true, (170321/1000000)⟩, ⟨69, true, (112403/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [66, 8, 81, 46, 56, 55, 90], ⟨17, true, (3131/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,6, false⟩, [67, 9, 82, 47, 95, 37, 8], ⟨67, true, (40049/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [68, 10, 83, 48, 22, 31, 87], ⟨127, true, (327239/1000000)⟩⟩, ⟨.polynomial 0, [9, 97, 92], ⟨23, true, (356321/1000000)⟩⟩, ⟨.polynomial 0, [79, 10, 98], ⟨236, false, (3349/31250)⟩⟩, ⟨.polynomial 76, [5, 96, 26], ⟨24, true, (560041/1000000)⟩⟩, ⟨.polynomial 77, [6, 21, 92], ⟨25, true, (54217/100000)⟩⟩, ⟨.polynomial 78, [13, 57, 91], ⟨28, true, (95463/200000)⟩⟩]
def state57 : List Endpoint := [⟨28, true, (95463/200000)⟩, ⟨25, true, (54217/100000)⟩, ⟨24, true, (560041/1000000)⟩, ⟨236, false, (3349/31250)⟩, ⟨23, true, (356321/1000000)⟩, ⟨127, true, (327239/1000000)⟩, ⟨67, true, (40049/200000)⟩, ⟨17, true, (3131/25000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨28, true, (95463/200000)⟩, ⟨25, true, (54217/100000)⟩, ⟨24, true, (560041/1000000)⟩, ⟨236, false, (3349/31250)⟩, ⟨23, true, (356321/1000000)⟩, ⟨127, true, (327239/1000000)⟩, ⟨67, true, (40049/200000)⟩, ⟨17, true, (3131/25000)⟩, ⟨27, true, (36167/125000)⟩, ⟨567, true, (24359/200000)⟩, ⟨136, false, (114373/500000)⟩, ⟨269, true, (19483/100000)⟩, ⟨267, true, (47397/500000)⟩, ⟨256, true, (139163/1000000)⟩, ⟨26, true, (170321/1000000)⟩, ⟨69, true, (112403/500000)⟩, ⟨579, true, (182587/1000000)⟩, ⟨137, false, (330027/1000000)⟩, ⟨27, false, (165991/500000)⟩, ⟨179, true, (11731/100000)⟩, ⟨467, true, (87579/500000)⟩, ⟨347, true, (229/800)⟩, ⟨157, true, (215447/1000000)⟩, ⟨57, true, (79917/500000)⟩, ⟨679, true, (35113/250000)⟩, ⟨369, true, (12827/62500)⟩, ⟨367, true, (145917/1000000)⟩, ⟨15, false, (17351/50000)⟩, ⟨49, true, (222463/1000000)⟩, ⟨69, false, (371431/1000000)⟩, ⟨59, true, (93061/500000)⟩, ⟨234, true, (46123/100000)⟩, ⟨48, false, (4251/6250)⟩, ⟨38, true, (24613/125000)⟩, ⟨24, false, (614249/1000000)⟩, ⟨279, true, (225563/1000000)⟩, ⟨37, true, (252431/1000000)⟩, ⟨137, true, (43287/200000)⟩, ⟨357, true, (259043/1000000)⟩, ⟨678, true, (101883/500000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨258, false, (11154209621/15625000000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨248, false, (27869684519/50000000000)⟩, ⟨123, false, (69459234591/125000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (1479119357/7812500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (25241057343/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 39, 40, 41, 47, 50, 51, 52, 54, 55, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 79, [36, 67, 21], ⟨34, true, (631681/1000000)⟩⟩, ⟨.polynomial 80, [68, 7, 21], ⟨46, true, (468403/1000000)⟩⟩, ⟨.polynomial 137, [25, 8, 11], ⟨56, true, (240937/500000)⟩⟩, ⟨.polynomial 83, [68, 15, 29], ⟨237, true, (333711/1000000)⟩⟩, ⟨.polynomial 84, [69, 15, 29], ⟨239, true, (246531/500000)⟩⟩, ⟨.polynomial 85, [67, 10, 27], ⟨125, true, (317843/500000)⟩⟩, ⟨.polynomial 148, [68, 41, 22], ⟨259, true, (10023/20000)⟩⟩, ⟨.polynomial 149, [19, 67, 46], ⟨278, true, (9789/25000)⟩⟩]
def state58 : List Endpoint := [⟨278, true, (9789/25000)⟩, ⟨259, true, (10023/20000)⟩, ⟨125, true, (317843/500000)⟩, ⟨239, true, (246531/500000)⟩, ⟨237, true, (333711/1000000)⟩, ⟨56, true, (240937/500000)⟩, ⟨46, true, (468403/1000000)⟩, ⟨34, true, (631681/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 150, [46, 45, 30], ⟨135, true, (27637/40000)⟩⟩, ⟨.polynomial 88, [47, 66, 25], ⟨359, true, (53463/100000)⟩⟩, ⟨.polynomial 91, [19, 26, 34], ⟨569, true, (222417/500000)⟩⟩, ⟨.polynomial 138, [15, 18, 81, 47, 29], ⟨13, true, (12821/62500)⟩⟩, ⟨.polynomial 118, [13, 79, 20, 80, 46], ⟨57, true, (83013/500000)⟩⟩, ⟨.polynomial 151, [83, 19, 27, 20, 31], ⟨16, true, (120349/1000000)⟩⟩, ⟨.polynomial 152, [12, 80, 42, 0, 43], ⟨14, true, (189361/1000000)⟩⟩, ⟨.polynomial 139, [12, 81, 45, 1, 44], ⟨15, true, (180959/1000000)⟩⟩]
def state59 : List Endpoint := [⟨15, true, (180959/1000000)⟩, ⟨14, true, (189361/1000000)⟩, ⟨16, true, (120349/1000000)⟩, ⟨57, true, (83013/500000)⟩, ⟨13, true, (12821/62500)⟩, ⟨569, true, (222417/500000)⟩, ⟨359, true, (53463/100000)⟩, ⟨135, true, (27637/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 153, [50, 67, 86, 47, 20], ⟨124, false, (33501/40000)⟩⟩, ⟨.polynomial 8, [21, 80, 19, 82, 61], ⟨234, true, (461933/1000000)⟩⟩, ⟨.polynomial 154, [22, 31, 19, 83, 62], ⟨235, true, (542083/1000000)⟩⟩, ⟨.polynomial 121, [23, 80, 89, 14, 70], ⟨29, true, (8157/40000)⟩⟩, ⟨.polynomial 9, [22, 80, 20, 83, 70], ⟨26, true, (4327/25000)⟩⟩, ⟨.polynomial 9, [23, 81, 21, 84, 65], ⟨248, true, (261463/500000)⟩⟩, ⟨.polynomial 155, [23, 82, 22, 35, 66], ⟨258, true, (633351/1000000)⟩⟩, ⟨.polynomial 94, [87, 83, 86, 0, 73], ⟨256, true, (34841/250000)⟩⟩]
def state60 : List Endpoint := [⟨256, true, (34841/250000)⟩, ⟨258, true, (633351/1000000)⟩, ⟨248, true, (261463/500000)⟩, ⟨26, true, (4327/25000)⟩, ⟨29, true, (8157/40000)⟩, ⟨235, true, (542083/1000000)⟩, ⟨234, true, (461933/1000000)⟩, ⟨124, false, (33501/40000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 156, [88, 16, 2, 86, 72], ⟨247, true, (178883/1000000)⟩⟩, ⟨.polynomial 157, [88, 17, 0, 85, 75], ⟨267, true, (95177/1000000)⟩⟩, ⟨.polynomial 158, [28, 81, 94, 4, 58], ⟨245, true, (10679/50000)⟩⟩, ⟨.polynomial 159, [97, 80, 93, 21, 54], ⟨129, true, (48821/250000)⟩⟩, ⟨.polynomial 26, [16, 81, 94, 19, 55], ⟨139, true, (12007/50000)⟩⟩, ⟨.polynomial 122, [8, 87, 98, 89, 32], ⟨68, true, (230903/1000000)⟩⟩, ⟨.polynomial 101, [28, 90, 0, 93, 73], ⟨26, true, (175111/1000000)⟩⟩, ⟨.polynomial 101, [29, 91, 1, 94, 75], ⟨468, true, (88129/250000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (88129/250000)⟩, ⟨26, true, (175111/1000000)⟩, ⟨68, true, (230903/1000000)⟩, ⟨139, true, (12007/50000)⟩, ⟨129, true, (48821/250000)⟩, ⟨245, true, (10679/50000)⟩, ⟨267, true, (95177/1000000)⟩, ⟨247, true, (178883/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨468, true, (88129/250000)⟩, ⟨26, true, (175111/1000000)⟩, ⟨68, true, (230903/1000000)⟩, ⟨139, true, (12007/50000)⟩, ⟨129, true, (48821/250000)⟩, ⟨245, true, (10679/50000)⟩, ⟨267, true, (95177/1000000)⟩, ⟨256, true, (34841/250000)⟩, ⟨248, true, (261463/500000)⟩, ⟨29, true, (8157/40000)⟩, ⟨235, true, (542083/1000000)⟩, ⟨234, true, (461933/1000000)⟩, ⟨124, false, (33501/40000)⟩, ⟨15, true, (180959/1000000)⟩, ⟨14, true, (189361/1000000)⟩, ⟨57, true, (83013/500000)⟩, ⟨13, true, (12821/62500)⟩, ⟨569, true, (222417/500000)⟩, ⟨359, true, (53463/100000)⟩, ⟨259, true, (10023/20000)⟩, ⟨125, true, (317843/500000)⟩, ⟨237, true, (333711/1000000)⟩, ⟨56, true, (240937/500000)⟩, ⟨46, true, (468403/1000000)⟩, ⟨34, true, (631681/1000000)⟩, ⟨24, true, (560041/1000000)⟩, ⟨23, true, (356321/1000000)⟩, ⟨67, true, (40049/200000)⟩, ⟨17, true, (3131/25000)⟩, ⟨27, true, (36167/125000)⟩, ⟨136, false, (114373/500000)⟩, ⟨69, true, (112403/500000)⟩, ⟨137, false, (330027/1000000)⟩, ⟨179, true, (11731/100000)⟩, ⟨467, true, (87579/500000)⟩, ⟨59, true, (93061/500000)⟩, ⟨38, true, (24613/125000)⟩, ⟨24, false, (614249/1000000)⟩, ⟨568, false, (230069/500000)⟩, ⟨456, true, (159921/1000000)⟩, ⟨126, false, (253359/1000000)⟩, ⟨468, false, (185697/500000)⟩, ⟨26, false, (184489/1000000)⟩, ⟨359, false, (323489/500000)⟩, ⟨135, false, (870469/1000000)⟩, ⟨259, false, (323489/500000)⟩, ⟨125, false, (99758942657/125000000000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 28, 29, 30, 31, 34, 36, 38, 39, 40, 42, 47, 49, 51, 52, 62, 65, 66, 72, 73, 74, 75, 76, 77, 78, 79, 81, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 98, 99, 100, 101, 102] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 101, [42, 41, 2, 56, 54], ⟨46, false, (505851/1000000)⟩⟩, ⟨.polynomial 101, [43, 42, 24, 55, 57], ⟨68, false, (268351/1000000)⟩⟩, ⟨.polynomial 160, [24, 56, 4, 9, 44], ⟨568, true, (83467/200000)⟩⟩, ⟨.polynomial 140, [30, 57, 5, 9, 45], ⟨678, true, (6877/31250)⟩⟩, ⟨.polynomial 161, [64, 4, 27, 56, 2], ⟨346, true, (142249/500000)⟩⟩, ⟨.polynomial 162, [4, 43, 7, 44, 5], ⟨56, false, (34721/62500)⟩⟩, ⟨.polynomial 163, [62, 58, 60, 1, 47], ⟨236, true, (1477/15625)⟩⟩, ⟨.polynomial 141, [63, 4, 61, 46, 48], ⟨256, true, (144549/1000000)⟩⟩]
def state62 : List Endpoint := [⟨256, true, (144549/1000000)⟩, ⟨236, true, (1477/15625)⟩, ⟨56, false, (34721/62500)⟩, ⟨346, true, (142249/500000)⟩, ⟨678, true, (6877/31250)⟩, ⟨568, true, (83467/200000)⟩, ⟨68, false, (268351/1000000)⟩, ⟨46, false, (505851/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 142, [64, 4, 62, 42, 49], ⟨267, true, (49483/500000)⟩⟩, ⟨.polynomial 32, [50, 56, 65, 45, 17, 69, 63], ⟨34, false, (759711/1000000)⟩⟩, ⟨.polynomial 36, [20, 68, 65, 34, 31, 69, 47], ⟨357, true, (10981/40000)⟩⟩, ⟨.polynomial 164, [59, 35, 14, 70, 29, 25, 55], ⟨49, true, (232951/1000000)⟩⟩, ⟨.polynomial 165, [60, 41, 16, 27, 31, 40, 58], ⟨79, true, (76493/500000)⟩⟩, ⟨.polynomial 166, [30, 38, 44, 18, 48, 69, 7], ⟨249, true, (566027/1000000)⟩⟩, ⟨.polynomial 42, [47, 24, 65, 34, 17, 69, 59], ⟨137, true, (112093/500000)⟩⟩, ⟨.polynomial 104, [31, 6, 0, 16, 43, 8, 55], ⟨37, true, (70451/250000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (70451/250000)⟩, ⟨137, true, (112093/500000)⟩, ⟨249, true, (566027/1000000)⟩, ⟨79, true, (76493/500000)⟩, ⟨49, true, (232951/1000000)⟩, ⟨357, true, (10981/40000)⟩, ⟨34, false, (759711/1000000)⟩, ⟨267, true, (49483/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 105, [75, 7, 55, 45, 39, 71, 10], ⟨247, true, (193449/1000000)⟩⟩, ⟨.polynomial 167, [3, 77, 5, 10, 26, 12, 54], ⟨369, true, (107999/500000)⟩⟩, ⟨.polynomial 168, [79, 0, 22, 78, 75, 11, 48], ⟨29, true, (51411/250000)⟩⟩, ⟨.polynomial 47, [32, 70, 67, 3, 76, 8, 51], ⟨59, true, (51941/250000)⟩⟩, ⟨.polynomial 51, [37, 78, 51, 70, 0, 54, 14], ⟨479, true, (22201/125000)⟩⟩, ⟨.polynomial 169, [55, 1, 48, 70, 79, 38, 20], ⟨579, true, (95269/500000)⟩⟩, ⟨.polynomial 170, [48, 1, 33, 9, 47, 73, 12], ⟨279, true, (3061/12500)⟩⟩, ⟨.polynomial 171, [16, 10, 83, 0, 24, 74, 70], ⟨679, true, (144459/1000000)⟩⟩]
def state64 : List Endpoint := [⟨679, true, (144459/1000000)⟩, ⟨279, true, (3061/12500)⟩, ⟨579, true, (95269/500000)⟩, ⟨479, true, (22201/125000)⟩, ⟨59, true, (51941/250000)⟩, ⟨29, true, (51411/250000)⟩, ⟨369, true, (107999/500000)⟩, ⟨247, true, (193449/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨679, true, (144459/1000000)⟩, ⟨279, true, (3061/12500)⟩, ⟨579, true, (95269/500000)⟩, ⟨479, true, (22201/125000)⟩, ⟨29, true, (51411/250000)⟩, ⟨247, true, (193449/1000000)⟩, ⟨37, true, (70451/250000)⟩, ⟨357, true, (10981/40000)⟩, ⟨267, true, (49483/500000)⟩, ⟨256, true, (144549/1000000)⟩, ⟨236, true, (1477/15625)⟩, ⟨56, false, (34721/62500)⟩, ⟨46, false, (505851/1000000)⟩, ⟨26, true, (175111/1000000)⟩, ⟨245, true, (10679/50000)⟩, ⟨124, false, (33501/40000)⟩, ⟨14, true, (189361/1000000)⟩, ⟨57, true, (83013/500000)⟩, ⟨24, true, (560041/1000000)⟩, ⟨27, true, (36167/125000)⟩, ⟨179, true, (11731/100000)⟩, ⟨467, true, (87579/500000)⟩, ⟨359, false, (323489/500000)⟩, ⟨23, false, (37048871681/100000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨345, true, (129531/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (178199787661/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 5, 7, 8, 13, 15, 16, 17, 18, 23, 25, 29, 36, 38, 39, 49, 53, 57, 58, 67, 71, 73, 75, 77, 79, 80, 82, 83, 84, 85] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 172, [18, 20, 16, 1, 32, 3, 15], ⟨79, true, (153531/1000000)⟩⟩, ⟨.polynomial 173, [19, 1, 29, 0, 14, 4, 13], ⟨279, true, (249643/1000000)⟩⟩, ⟨.polynomial 53, [15, 33, 12], ⟨23, true, (362639/1000000)⟩⟩, ⟨.polynomial 53, [26, 34, 13], ⟨26, false, (182961/1000000)⟩⟩, ⟨.polynomial 54, [0, 16, 32], ⟨24, false, (148953/250000)⟩⟩, ⟨.polynomial 110, [1, 16, 14], ⟨25, false, (148487/250000)⟩⟩, ⟨.polynomial 111, [25, 23, 33], ⟨25, true, (274181/500000)⟩⟩, ⟨.polynomial 174, [3, 26, 15], ⟨67, true, (205341/1000000)⟩⟩]
def state65 : List Endpoint := [⟨67, true, (205341/1000000)⟩, ⟨25, true, (274181/500000)⟩, ⟨25, false, (148487/250000)⟩, ⟨24, false, (148953/250000)⟩, ⟨26, false, (182961/1000000)⟩, ⟨23, true, (362639/1000000)⟩, ⟨279, true, (249643/1000000)⟩, ⟨79, true, (153531/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 129, [37, 0, 29], ⟨46, true, (473499/1000000)⟩⟩, ⟨.polynomial 64, [36, 7, 11], ⟨259, true, (533181/1000000)⟩⟩, ⟨.polynomial 68, [17, 35, 12], ⟨359, true, (558063/1000000)⟩⟩, ⟨.polynomial 70, [1, 5], ⟨59, true, (223619/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [35, 22, 43, 25, 31, 18], ⟨67, true, (205823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,5, false⟩, [36, 23, 44, 26, 43, 27, 39], ⟨456, true, (81523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,9, false⟩, [37, 24, 45, 27, 2, 4, 3], ⟨569, true, (459399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, true⟩, [10, 20, 44, 34, 8, 45], ⟨57, true, (17213/100000)⟩⟩]
def state66 : List Endpoint := [⟨57, true, (17213/100000)⟩, ⟨569, true, (459399/1000000)⟩, ⟨456, true, (81523/500000)⟩, ⟨67, true, (205823/1000000)⟩, ⟨59, true, (223619/1000000)⟩, ⟨359, true, (558063/1000000)⟩, ⟨259, true, (533181/1000000)⟩, ⟨46, true, (473499/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [10, 43, 0, 35, 7, 44, 2], ⟨467, true, (1867/10000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,2, true⟩, [29, 0, 4, 46, 12, 13], ⟨27, false, (37501/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [30, 1, 5, 47, 6, 42, 3], ⟨579, true, (20857/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [41, 0, 44, 26, 16, 12, 23], ⟨27, true, (305519/1000000)⟩⟩]
def state67 : List Endpoint := [⟨27, true, (305519/1000000)⟩, ⟨579, true, (20857/100000)⟩, ⟨27, false, (37501/125000)⟩, ⟨467, true, (1867/10000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact false_of_endpoints (index := areaIndex (0,2,7))
    (l := 0) (u := 2) (low := (305519/1000000)) (high := (37501/125000))
    hstate67 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAEQ
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmmm
