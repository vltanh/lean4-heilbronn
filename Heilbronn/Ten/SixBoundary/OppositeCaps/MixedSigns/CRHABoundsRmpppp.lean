module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the HA/CR route BoundsRmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRmpppp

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (6,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (2,6,4) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (4,7,1) false) :: (Bracket.fact (7,8,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 5, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,4) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (1,[479, 28]), (-1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (1,[578, 24]), (-1,[78, 245]), (-1,[58, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (3,8,4,5,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(1,[36, 456]), (-1,[46, 356]), (-1,[56, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 68, 65], ⟨456, false, (63/125)⟩⟩, ⟨.polynomial 1, [75, 66, 74, 69, 9], ⟨36, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [36, 30, 35, 34, 2], ⟨356, true, (184147/1000000)⟩⟩, ⟨.polynomial 3, [75, 22, 62, 37, 9], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [42, 59, 29, 75, 39, 65, 4], ⟨47, true, (107343/1000000)⟩⟩, ⟨.polynomial 5, [55, 60, 48, 72, 52, 68, 18], ⟨457, true, (21037/200000)⟩⟩, ⟨.polynomial 6, [53, 59, 46, 73, 51, 61, 19], ⟨479, true, (21037/200000)⟩⟩, ⟨.polynomial 7, [45, 63, 39, 73, 44, 66, 16], ⟨146, true, (54427/500000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (54427/500000)⟩, ⟨479, true, (21037/200000)⟩, ⟨457, true, (21037/200000)⟩, ⟨47, true, (107343/1000000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨356, true, (184147/1000000)⟩, ⟨36, true, (11851/125000)⟩, ⟨456, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 54, 63, 58, 71, 55, 24], ⟨578, true, (112813/1000000)⟩⟩, ⟨.polynomial 9, [70, 55, 64, 58, 69, 56, 25], ⟨178, true, (33103/250000)⟩⟩, ⟨.polynomial 10, [65, 55, 63, 57, 64, 56, 26], ⟨789, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [80, 43, 76, 49, 79, 45, 22], ⟨456, true, (39731/250000)⟩⟩, ⟨.polynomial 12, [80, 8, 68, 50, 78, 44, 23], ⟨469, true, (56543/500000)⟩⟩, ⟨.polynomial 13, [78, 44, 71, 47, 77, 45, 24], ⟨567, true, (3507/31250)⟩⟩, ⟨.polynomial 14, [79, 44, 71, 48, 77, 46, 25], ⟨568, true, (138433/1000000)⟩⟩, ⟨.polynomial 15, [86, 10, 51], ⟨34, true, (293343/1000000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (293343/1000000)⟩, ⟨568, true, (138433/1000000)⟩, ⟨567, true, (3507/31250)⟩, ⟨469, true, (56543/500000)⟩, ⟨456, true, (39731/250000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (33103/250000)⟩, ⟨578, true, (112813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 81, 4], ⟨45, true, (86231/250000)⟩⟩, ⟨.polynomial 17, [85, 79, 9], ⟨14, true, (147427/500000)⟩⟩, ⟨.polynomial 18, [86, 74, 5], ⟨49, true, (149543/500000)⟩⟩, ⟨.polynomial 19, [84, 77, 5], ⟨57, true, (18639/62500)⟩⟩, ⟨.polynomial 20, [85, 77, 5], ⟨58, true, (324433/1000000)⟩⟩, ⟨.polynomial 21, [68, 64, 15], ⟨245, true, (58237/200000)⟩⟩, ⟨.polynomial 22, [69, 62, 15], ⟨249, true, (58237/200000)⟩⟩, ⟨.polynomial 23, [84, 37], ⟨127, true, (80399/500000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (80399/500000)⟩, ⟨249, true, (58237/200000)⟩, ⟨245, true, (58237/200000)⟩, ⟨58, true, (324433/1000000)⟩, ⟨57, true, (18639/62500)⟩, ⟨49, true, (149543/500000)⟩, ⟨14, true, (147427/500000)⟩, ⟨45, true, (86231/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [40, 71, 19, 100, 39, 32], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [41, 72, 20, 101, 95, 76, 60], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [41, 70, 91, 103, 42, 30], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [40, 68, 82, 103, 41, 32], ⟨17, false, (579687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [41, 69, 83, 104, 11, 6, 54], ⟨457, true, (82863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [42, 70, 84, 105, 97, 77, 52], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [43, 71, 85, 106, 11, 7, 51], ⟨479, true, (1979/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [43, 28, 96, 29, 41, 32], ⟨368, false, (51451/100000)⟩⟩]
def state3 : List Endpoint := [⟨368, false, (51451/100000)⟩, ⟨479, true, (1979/12500)⟩, ⟨467, true, (123053/1000000)⟩, ⟨457, true, (82863/500000)⟩, ⟨17, false, (579687/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨57, false, (597/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨368, false, (51451/100000)⟩, ⟨479, true, (1979/12500)⟩, ⟨467, true, (123053/1000000)⟩, ⟨457, true, (82863/500000)⟩, ⟨17, false, (579687/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨58, true, (324433/1000000)⟩, ⟨57, true, (18639/62500)⟩, ⟨49, true, (149543/500000)⟩, ⟨14, true, (147427/500000)⟩, ⟨45, true, (86231/250000)⟩, ⟨34, true, (293343/1000000)⟩, ⟨456, true, (39731/250000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (33103/250000)⟩, ⟨578, true, (112813/1000000)⟩, ⟨146, true, (54427/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 70, 71, 73, 74, 75, 78, 79, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 97, 100, 103, 105, 107, 109, 110] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [29, 6, 60, 70, 12, 50, 40], ⟨147, true, (37591/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [28, 16, 69, 70, 15, 72], ⟨36, true, (96741/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [29, 17, 70, 71, 33, 53], ⟨356, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [29, 22, 70, 72, 63, 41, 20], ⟨678, true, (97867/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [8, 39, 67, 71, 17, 46, 7], ⟨456, true, (165801/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 40, 68, 72, 16, 44, 6], ⟨469, true, (68271/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [10, 41, 69, 73, 15, 43, 24], ⟨568, true, (156397/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [11, 42, 70, 74, 66, 41, 23], ⟨689, true, (63009/500000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (63009/500000)⟩, ⟨568, true, (156397/1000000)⟩, ⟨469, true, (68271/500000)⟩, ⟨456, true, (165801/1000000)⟩, ⟨678, true, (97867/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨36, true, (96741/1000000)⟩, ⟨147, true, (37591/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [13, 10, 61, 64, 65, 56, 51], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [9, 5, 0, 53, 83, 82, 81], ⟨27, true, (6331/50000)⟩⟩, ⟨.polynomial 24, [0, 70, 62], ⟨28, true, (15631/50000)⟩⟩, ⟨.polynomial 25, [9, 78, 57], ⟨13, true, (282741/1000000)⟩⟩, ⟨.polynomial 26, [82, 72, 3], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 0, [82, 81, 8], ⟨45, true, (351801/1000000)⟩⟩, ⟨.polynomial 27, [83, 75, 8], ⟨49, true, (161271/500000)⟩⟩, ⟨.polynomial 28, [83, 77, 8], ⟨58, true, (342397/1000000)⟩⟩]
def state5 : List Endpoint := [⟨58, true, (342397/1000000)⟩, ⟨49, true, (161271/500000)⟩, ⟨45, true, (351801/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, true, (282741/1000000)⟩, ⟨28, true, (15631/50000)⟩, ⟨27, true, (6331/50000)⟩, ⟨378, true, (60987/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [78, 77, 8], ⟨89, true, (156009/500000)⟩⟩, ⟨.polynomial 30, [73, 71, 20], ⟨245, true, (175863/500000)⟩⟩, ⟨.polynomial 31, [74, 26, 17], ⟨124, true, (441753/1000000)⟩⟩, ⟨.polynomial 32, [68, 63, 21], ⟨346, true, (309053/1000000)⟩⟩, ⟨.polynomial 33, [65, 11, 37], ⟨138, true, (173693/500000)⟩⟩, ⟨.polynomial 34, [65, 12, 17], ⟨368, true, (312841/1000000)⟩⟩, ⟨.polynomial 35, [73, 1, 70, 69, 45], ⟨358, true, (46991/500000)⟩⟩, ⟨.polynomial 2, [70, 1, 0, 69, 44], ⟨356, true, (41019/200000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (41019/200000)⟩, ⟨358, true, (46991/500000)⟩, ⟨368, true, (312841/1000000)⟩, ⟨138, true, (173693/500000)⟩, ⟨346, true, (309053/1000000)⟩, ⟨124, true, (441753/1000000)⟩, ⟨245, true, (175863/500000)⟩, ⟨89, true, (156009/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [11, 65, 8, 72, 46], ⟨48, true, (26271/250000)⟩⟩, ⟨.polynomial 7, [75, 86, 71, 10, 5, 89, 53], ⟨146, true, (117009/1000000)⟩⟩, ⟨.polynomial 37, [72, 9, 4, 90, 5, 87, 54], ⟨168, true, (107727/1000000)⟩⟩, ⟨.polynomial 8, [37, 82, 87, 9, 11, 83, 60], ⟨578, true, (133751/1000000)⟩⟩, ⟨.polynomial 9, [94, 83, 88, 9, 93, 84, 61], ⟨178, true, (134749/1000000)⟩⟩, ⟨.polynomial 38, [17, 81, 74, 18, 95, 86, 53], ⟨37, true, (96881/1000000)⟩⟩, ⟨.polynomial 11, [16, 76, 98, 80, 99, 77, 60], ⟨456, true, (169183/1000000)⟩⟩, ⟨.polynomial 39, [69, 19, 91, 81, 6, 76, 52], ⟨47, true, (27369/250000)⟩⟩]
def state7 : List Endpoint := [⟨47, true, (27369/250000)⟩, ⟨456, true, (169183/1000000)⟩, ⟨37, true, (96881/1000000)⟩, ⟨178, true, (134749/1000000)⟩, ⟨578, true, (133751/1000000)⟩, ⟨168, true, (107727/1000000)⟩, ⟨146, true, (117009/1000000)⟩, ⟨48, true, (26271/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨47, true, (27369/250000)⟩, ⟨456, true, (169183/1000000)⟩, ⟨37, true, (96881/1000000)⟩, ⟨178, true, (134749/1000000)⟩, ⟨578, true, (133751/1000000)⟩, ⟨168, true, (107727/1000000)⟩, ⟨146, true, (117009/1000000)⟩, ⟨48, true, (26271/250000)⟩, ⟨356, true, (41019/200000)⟩, ⟨368, true, (312841/1000000)⟩, ⟨138, true, (173693/500000)⟩, ⟨346, true, (309053/1000000)⟩, ⟨245, true, (175863/500000)⟩, ⟨58, true, (342397/1000000)⟩, ⟨28, true, (15631/50000)⟩, ⟨27, true, (6331/50000)⟩, ⟨378, true, (60987/500000)⟩, ⟨356, false, (77947/125000)⟩, ⟨36, true, (96741/1000000)⟩, ⟨368, false, (51451/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨57, true, (18639/62500)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 21, 22, 23, 29, 30, 32, 37, 39, 40, 42, 52, 53, 54, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 98, 99, 100, 101, 103, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 13, [61, 43, 58, 45, 23, 44, 31], ⟨567, true, (114933/1000000)⟩⟩, ⟨.polynomial 14, [62, 11, 58, 46, 14, 45, 32], ⟨568, true, (157003/1000000)⟩⟩, ⟨.polynomial 15, [4, 2, 49], ⟨34, true, (299357/1000000)⟩⟩, ⟨.polynomial 40, [5, 59, 19], ⟨38, true, (62371/200000)⟩⟩, ⟨.polynomial 16, [66, 65, 5], ⟨45, true, (355183/1000000)⟩⟩, ⟨.polynomial 17, [67, 65, 11], ⟨14, true, (303009/1000000)⟩⟩, ⟨.polynomial 19, [67, 64, 5], ⟨57, true, (300933/1000000)⟩⟩, ⟨.polynomial 20, [68, 64, 5], ⟨58, true, (343003/1000000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (343003/1000000)⟩, ⟨57, true, (300933/1000000)⟩, ⟨14, true, (303009/1000000)⟩, ⟨45, true, (355183/1000000)⟩, ⟨38, true, (62371/200000)⟩, ⟨34, true, (299357/1000000)⟩, ⟨568, true, (157003/1000000)⟩, ⟨567, true, (114933/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [68, 65, 13], ⟨18, true, (293727/1000000)⟩⟩, ⟨.polynomial 42, [68, 30], ⟨15, true, (116181/1000000)⟩⟩, ⟨.polynomial 43, [19, 27], ⟨358, true, (61073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [45, 64, 11, 26, 7, 65, 57], ⟨378, true, (122497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [45, 61, 68, 27, 7, 24, 52], ⟨457, true, (88583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [45, 21, 74, 31, 20, 59, 53], ⟨468, true, (95827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [44, 2, 70, 16, 45, 42], ⟨17, false, (577709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [45, 3, 71, 17, 9, 63, 54], ⟨147, true, (191243/1000000)⟩⟩]
def state9 : List Endpoint := [⟨147, true, (191243/1000000)⟩, ⟨17, false, (577709/1000000)⟩, ⟨468, true, (95827/1000000)⟩, ⟨457, true, (88583/500000)⟩, ⟨378, true, (122497/1000000)⟩, ⟨358, true, (61073/500000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨18, true, (293727/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [46, 4, 72, 18, 78, 27, 2], ⟨467, true, (2006/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [46, 18, 78, 79, 14, 80], ⟨36, true, (6097/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [47, 19, 79, 80, 74, 56, 22], ⟨678, true, (24623/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [4, 54, 77, 79, 14, 60, 6], ⟨456, true, (169439/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [5, 55, 78, 80, 12, 57, 24], ⟨568, true, (173733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [41, 4, 71, 74, 75, 67, 30], ⟨378, true, (63623/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [41, 3, 0, 64, 87, 86, 36], ⟨27, true, (132697/1000000)⟩⟩, ⟨.polynomial 24, [0, 79, 72], ⟨28, true, (318697/1000000)⟩⟩]
def state10 : List Endpoint := [⟨28, true, (318697/1000000)⟩, ⟨27, true, (132697/1000000)⟩, ⟨378, true, (63623/500000)⟩, ⟨568, true, (173733/1000000)⟩, ⟨456, true, (169439/1000000)⟩, ⟨678, true, (24623/250000)⟩, ⟨36, true, (6097/62500)⟩, ⟨467, true, (2006/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [6, 84, 68], ⟨13, true, (8861/31250)⟩⟩, ⟨.polynomial 26, [27, 81, 3], ⟨38, true, (317127/1000000)⟩⟩, ⟨.polynomial 0, [88, 87, 6], ⟨45, true, (355439/1000000)⟩⟩, ⟨.polynomial 28, [88, 84, 6], ⟨58, true, (359733/1000000)⟩⟩, ⟨.polynomial 30, [81, 79, 15], ⟨245, true, (181583/500000)⟩⟩, ⟨.polynomial 31, [82, 51, 13], ⟨124, true, (445041/1000000)⟩⟩, ⟨.polynomial 32, [77, 72, 13], ⟨346, true, (19649/62500)⟩⟩, ⟨.polynomial 33, [74, 9, 34], ⟨138, true, (70999/200000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (70999/200000)⟩, ⟨346, true, (19649/62500)⟩, ⟨124, true, (445041/1000000)⟩, ⟨245, true, (181583/500000)⟩, ⟨58, true, (359733/1000000)⟩, ⟨45, true, (355439/1000000)⟩, ⟨38, true, (317127/1000000)⟩, ⟨13, true, (8861/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨138, true, (70999/200000)⟩, ⟨346, true, (19649/62500)⟩, ⟨124, true, (445041/1000000)⟩, ⟨245, true, (181583/500000)⟩, ⟨58, true, (359733/1000000)⟩, ⟨45, true, (355439/1000000)⟩, ⟨38, true, (317127/1000000)⟩, ⟨13, true, (8861/31250)⟩, ⟨28, true, (318697/1000000)⟩, ⟨27, true, (132697/1000000)⟩, ⟨378, true, (63623/500000)⟩, ⟨678, true, (24623/250000)⟩, ⟨36, true, (6097/62500)⟩, ⟨358, true, (61073/500000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨18, true, (293727/1000000)⟩, ⟨57, true, (300933/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨368, false, (51451/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 21, 22, 23, 25, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [39, 10, 11], ⟨368, true, (159369/500000)⟩⟩, ⟨.polynomial 2, [43, 0, 14, 42, 23], ⟨356, true, (106259/500000)⟩⟩, ⟨.polynomial 36, [8, 39, 6, 45, 25], ⟨48, true, (27341/250000)⟩⟩, ⟨.polynomial 44, [48, 61, 44, 8, 4, 17, 32], ⟨146, true, (62209/500000)⟩⟩, ⟨.polynomial 45, [45, 8, 3, 18, 4, 62, 33], ⟨168, true, (23617/200000)⟩⟩, ⟨.polynomial 8, [21, 54, 58, 8, 9, 55, 36], ⟨578, true, (68997/500000)⟩⟩, ⟨.polynomial 9, [62, 55, 59, 8, 21, 56, 37], ⟨178, true, (137177/1000000)⟩⟩, ⟨.polynomial 38, [14, 53, 47, 15, 63, 58, 31], ⟨37, true, (24411/250000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (24411/250000)⟩, ⟨178, true, (137177/1000000)⟩, ⟨578, true, (68997/500000)⟩, ⟨168, true, (23617/200000)⟩, ⟨146, true, (62209/500000)⟩, ⟨48, true, (27341/250000)⟩, ⟨356, true, (106259/500000)⟩, ⟨368, true, (159369/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [13, 49, 66, 53, 67, 50, 36], ⟨456, true, (5303/31250)⟩⟩, ⟨.polynomial 39, [44, 16, 62, 54, 6, 49, 31], ⟨47, true, (55081/500000)⟩⟩, ⟨.polynomial 13, [68, 50, 65, 52, 26, 51, 38], ⟨567, true, (57657/500000)⟩⟩, ⟨.polynomial 15, [3, 1, 55], ⟨34, true, (150403/500000)⟩⟩, ⟨.polynomial 16, [71, 70, 3], ⟨45, true, (22231/62500)⟩⟩, ⟨.polynomial 17, [72, 70, 9], ⟨14, true, (155209/500000)⟩⟩, ⟨.polynomial 19, [72, 69, 3], ⟨57, true, (150657/500000)⟩⟩, ⟨.polynomial 41, [72, 69, 10], ⟨18, true, (60817/200000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (60817/200000)⟩, ⟨57, true, (150657/500000)⟩, ⟨14, true, (155209/500000)⟩, ⟨45, true, (22231/62500)⟩, ⟨34, true, (150403/500000)⟩, ⟨567, true, (57657/500000)⟩, ⟨47, true, (55081/500000)⟩, ⟨456, true, (5303/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [15, 33], ⟨358, true, (124449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [47, 63, 70, 26, 4, 20, 54], ⟨457, true, (179097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 16, 76, 30, 15, 61, 55], ⟨468, true, (96967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [46, 29, 72, 11, 47, 44], ⟨17, false, (71437/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [47, 30, 73, 12, 6, 65, 56], ⟨147, true, (97307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,6, false⟩, [48, 31, 74, 13, 80, 22, 2], ⟨467, true, (129443/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [48, 13, 80, 81, 10, 82], ⟨36, true, (97747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [49, 14, 81, 82, 76, 58, 17], ⟨678, true, (12383/125000)⟩⟩]
def state14 : List Endpoint := [⟨678, true, (12383/125000)⟩, ⟨36, true, (97747/1000000)⟩, ⟨467, true, (129443/1000000)⟩, ⟨147, true, (97307/500000)⟩, ⟨17, false, (71437/125000)⟩, ⟨468, true, (96967/1000000)⟩, ⟨457, true, (179097/1000000)⟩, ⟨358, true, (124449/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [4, 56, 79, 81, 11, 62, 6], ⟨456, true, (5323/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [5, 57, 80, 82, 29, 59, 19], ⟨568, true, (22469/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [45, 4, 73, 76, 77, 69, 25], ⟨378, true, (25633/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [45, 3, 0, 66, 89, 88, 35], ⟨27, true, (26759/200000)⟩⟩, ⟨.polynomial 24, [0, 81, 74], ⟨28, true, (63959/200000)⟩⟩, ⟨.polynomial 25, [6, 86, 70], ⟨13, true, (283747/1000000)⟩⟩, ⟨.polynomial 26, [22, 83, 3], ⟨38, true, (318809/1000000)⟩⟩, ⟨.polynomial 0, [90, 89, 6], ⟨45, true, (22271/62500)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (22271/62500)⟩, ⟨38, true, (318809/1000000)⟩, ⟨13, true, (283747/1000000)⟩, ⟨28, true, (63959/200000)⟩, ⟨27, true, (26759/200000)⟩, ⟨378, true, (25633/200000)⟩, ⟨568, true, (22469/125000)⟩, ⟨456, true, (5323/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [90, 86, 6], ⟨58, true, (45719/125000)⟩⟩, ⟨.polynomial 30, [83, 81, 15], ⟨245, true, (365097/1000000)⟩⟩, ⟨.polynomial 31, [84, 54, 13], ⟨124, true, (112103/250000)⟩⟩, ⟨.polynomial 46, [85, 82, 13], ⟨246, true, (315443/1000000)⟩⟩, ⟨.polynomial 32, [80, 75, 14], ⟨346, true, (315443/1000000)⟩⟩, ⟨.polynomial 33, [77, 10, 30], ⟨138, true, (179171/500000)⟩⟩, ⟨.polynomial 34, [77, 11, 14], ⟨368, true, (320229/1000000)⟩⟩, ⟨.polynomial 2, [81, 0, 22, 80, 61], ⟨356, true, (106873/500000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (106873/500000)⟩, ⟨368, true, (320229/1000000)⟩, ⟨138, true, (179171/500000)⟩, ⟨346, true, (315443/1000000)⟩, ⟨246, true, (315443/1000000)⟩, ⟨124, true, (112103/250000)⟩, ⟨245, true, (365097/1000000)⟩, ⟨58, true, (45719/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨356, true, (106873/500000)⟩, ⟨368, true, (320229/1000000)⟩, ⟨138, true, (179171/500000)⟩, ⟨346, true, (315443/1000000)⟩, ⟨246, true, (315443/1000000)⟩, ⟨124, true, (112103/250000)⟩, ⟨245, true, (365097/1000000)⟩, ⟨58, true, (45719/125000)⟩, ⟨45, true, (22271/62500)⟩, ⟨38, true, (318809/1000000)⟩, ⟨13, true, (283747/1000000)⟩, ⟨28, true, (63959/200000)⟩, ⟨27, true, (26759/200000)⟩, ⟨378, true, (25633/200000)⟩, ⟨456, true, (5323/31250)⟩, ⟨36, true, (97747/1000000)⟩, ⟨468, true, (96967/1000000)⟩, ⟨18, true, (60817/200000)⟩, ⟨57, true, (150657/500000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨368, false, (51451/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 24, 25, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [9, 40, 7, 46, 26], ⟨48, true, (6913/62500)⟩⟩, ⟨.polynomial 44, [49, 62, 45, 9, 4, 20, 33], ⟨146, true, (62327/500000)⟩⟩, ⟨.polynomial 45, [46, 9, 3, 21, 4, 63, 34], ⟨168, true, (29819/250000)⟩⟩, ⟨.polynomial 8, [21, 55, 59, 9, 10, 56, 37], ⟨578, true, (139117/1000000)⟩⟩, ⟨.polynomial 9, [63, 56, 60, 9, 21, 57, 38], ⟨178, true, (139027/1000000)⟩⟩, ⟨.polynomial 38, [15, 54, 48, 16, 64, 59, 32], ⟨37, true, (24447/250000)⟩⟩, ⟨.polynomial 39, [44, 16, 62, 54, 5, 49, 31], ⟨47, true, (27589/250000)⟩⟩, ⟨.polynomial 13, [68, 50, 65, 52, 25, 51, 38], ⟨567, true, (14421/125000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (14421/125000)⟩, ⟨47, true, (27589/250000)⟩, ⟨37, true, (24447/250000)⟩, ⟨178, true, (139027/1000000)⟩, ⟨578, true, (139117/1000000)⟩, ⟨168, true, (29819/250000)⟩, ⟨146, true, (62327/500000)⟩, ⟨48, true, (6913/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 15, [2, 1, 55], ⟨34, true, (37643/125000)⟩⟩, ⟨.polynomial 17, [71, 69, 7], ⟨14, true, (155327/500000)⟩⟩, ⟨.polynomial 19, [71, 68, 2], ⟨57, true, (37671/125000)⟩⟩, ⟨.polynomial 41, [71, 68, 8], ⟨18, true, (76319/250000)⟩⟩, ⟨.polynomial 43, [13, 32], ⟨358, true, (125031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [46, 62, 69, 25, 21, 19, 53], ⟨457, true, (22439/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [47, 63, 70, 26, 76, 18, 30], ⟨467, true, (129863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 15, 76, 30, 14, 61, 55], ⟨468, true, (97293/1000000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (97293/1000000)⟩, ⟨467, true, (129863/1000000)⟩, ⟨457, true, (22439/125000)⟩, ⟨358, true, (125031/1000000)⟩, ⟨18, true, (76319/250000)⟩, ⟨57, true, (37671/125000)⟩, ⟨14, true, (155327/500000)⟩, ⟨34, true, (37643/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [46, 29, 72, 10, 47, 44], ⟨17, false, (285147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [47, 30, 73, 11, 7, 65, 56], ⟨147, true, (97507/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [47, 32, 79, 80, 9, 81], ⟨36, true, (97793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [48, 33, 80, 81, 75, 57, 15], ⟨678, true, (19843/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [3, 55, 78, 80, 28, 61, 6], ⟨456, true, (170607/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [4, 56, 79, 81, 28, 58, 17], ⟨568, true, (90789/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [44, 7, 72, 75, 76, 68, 23], ⟨378, true, (128397/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [44, 3, 0, 65, 88, 87, 34], ⟨27, true, (66997/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (66997/500000)⟩, ⟨378, true, (128397/1000000)⟩, ⟨568, true, (90789/500000)⟩, ⟨456, true, (170607/1000000)⟩, ⟨678, true, (19843/200000)⟩, ⟨36, true, (97793/1000000)⟩, ⟨147, true, (97507/500000)⟩, ⟨17, false, (285147/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [0, 80, 73], ⟨28, true, (159997/500000)⟩⟩, ⟨.polynomial 25, [6, 85, 69], ⟨13, true, (283793/1000000)⟩⟩, ⟨.polynomial 26, [20, 82, 3], ⟨38, true, (63837/200000)⟩⟩, ⟨.polynomial 0, [89, 88, 6], ⟨45, true, (356607/1000000)⟩⟩, ⟨.polynomial 28, [89, 85, 6], ⟨58, true, (183789/500000)⟩⟩, ⟨.polynomial 30, [82, 80, 15], ⟨245, true, (45689/125000)⟩⟩, ⟨.polynomial 31, [83, 53, 12], ⟨124, true, (112203/250000)⟩⟩, ⟨.polynomial 46, [84, 81, 16], ⟨246, true, (315863/1000000)⟩⟩]
def state20 : List Endpoint := [⟨246, true, (315863/1000000)⟩, ⟨124, true, (112203/250000)⟩, ⟨245, true, (45689/125000)⟩, ⟨58, true, (183789/500000)⟩, ⟨45, true, (356607/1000000)⟩, ⟨38, true, (63837/200000)⟩, ⟨13, true, (283793/1000000)⟩, ⟨28, true, (159997/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨246, true, (315863/1000000)⟩, ⟨124, true, (112203/250000)⟩, ⟨245, true, (45689/125000)⟩, ⟨58, true, (183789/500000)⟩, ⟨45, true, (356607/1000000)⟩, ⟨38, true, (63837/200000)⟩, ⟨13, true, (283793/1000000)⟩, ⟨28, true, (159997/500000)⟩, ⟨27, true, (66997/500000)⟩, ⟨378, true, (128397/1000000)⟩, ⟨456, true, (170607/1000000)⟩, ⟨678, true, (19843/200000)⟩, ⟨36, true, (97793/1000000)⟩, ⟨468, true, (97293/1000000)⟩, ⟨467, true, (129863/1000000)⟩, ⟨358, true, (125031/1000000)⟩, ⟨18, true, (76319/250000)⟩, ⟨57, true, (37671/125000)⟩, ⟨178, true, (139027/1000000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨368, false, (51451/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 19, 20, 21, 27, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [47, 42, 14], ⟨346, true, (315863/1000000)⟩⟩, ⟨.polynomial 33, [44, 10, 19], ⟨138, true, (45053/125000)⟩⟩, ⟨.polynomial 34, [44, 11, 13], ⟨368, true, (80153/250000)⟩⟩, ⟨.polynomial 2, [48, 0, 18, 47, 28], ⟨356, true, (10703/50000)⟩⟩, ⟨.polynomial 36, [9, 44, 7, 50, 30], ⟨48, true, (27741/250000)⟩⟩, ⟨.polynomial 44, [53, 66, 49, 9, 4, 24, 37], ⟨146, true, (62369/500000)⟩⟩, ⟨.polynomial 45, [50, 9, 3, 25, 4, 67, 38], ⟨168, true, (59871/500000)⟩⟩, ⟨.polynomial 8, [24, 59, 63, 9, 10, 60, 41], ⟨578, true, (69713/500000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (69713/500000)⟩, ⟨168, true, (59871/500000)⟩, ⟨146, true, (62369/500000)⟩, ⟨48, true, (27741/250000)⟩, ⟨356, true, (10703/50000)⟩, ⟨368, true, (80153/250000)⟩, ⟨138, true, (45053/125000)⟩, ⟨346, true, (315863/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [67, 60, 64, 9, 24, 61, 42], ⟨178, true, (69621/500000)⟩⟩, ⟨.polynomial 38, [15, 58, 52, 16, 68, 63, 36], ⟨37, true, (19563/200000)⟩⟩, ⟨.polynomial 39, [48, 16, 66, 58, 5, 53, 35], ⟨47, true, (11041/100000)⟩⟩, ⟨.polynomial 13, [72, 54, 69, 56, 28, 55, 42], ⟨567, true, (7211/62500)⟩⟩, ⟨.polynomial 15, [2, 1, 59], ⟨34, true, (12049/40000)⟩⟩, ⟨.polynomial 17, [75, 73, 7], ⟨14, true, (155369/500000)⟩⟩, ⟨.polynomial 19, [75, 72, 2], ⟨57, true, (4709/15625)⟩⟩, ⟨.polynomial 41, [75, 72, 8], ⟨18, true, (152871/500000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (152871/500000)⟩, ⟨57, true, (4709/15625)⟩, ⟨14, true, (155369/500000)⟩, ⟨34, true, (12049/40000)⟩, ⟨567, true, (7211/62500)⟩, ⟨47, true, (11041/100000)⟩, ⟨37, true, (19563/200000)⟩, ⟨178, true, (69621/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [13, 36], ⟨358, true, (6259/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [50, 66, 73, 25, 21, 19, 57], ⟨457, true, (179623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [51, 67, 74, 26, 80, 18, 31], ⟨467, true, (16251/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 15, 80, 31, 14, 65, 59], ⟨468, true, (97387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [50, 29, 76, 10, 51, 48], ⟨17, false, (569991/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [51, 30, 77, 11, 7, 69, 60], ⟨147, true, (2439/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [51, 32, 83, 84, 9, 85], ⟨36, true, (24451/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [52, 33, 84, 85, 79, 61, 15], ⟨678, true, (99257/1000000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (99257/1000000)⟩, ⟨36, true, (24451/250000)⟩, ⟨147, true, (2439/12500)⟩, ⟨17, false, (569991/1000000)⟩, ⟨468, true, (97387/1000000)⟩, ⟨467, true, (16251/125000)⟩, ⟨457, true, (179623/1000000)⟩, ⟨358, true, (6259/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [3, 59, 82, 84, 28, 65, 6], ⟨456, true, (85347/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [4, 60, 83, 85, 28, 62, 17], ⟨568, true, (182107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [48, 7, 76, 79, 80, 72, 23], ⟨378, true, (128457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [48, 3, 0, 69, 92, 91, 34], ⟨27, true, (13403/100000)⟩⟩, ⟨.polynomial 24, [0, 84, 77], ⟨28, true, (32003/100000)⟩⟩, ⟨.polynomial 25, [6, 89, 73], ⟨13, true, (70951/250000)⟩⟩, ⟨.polynomial 26, [20, 86, 3], ⟨38, true, (39909/125000)⟩⟩, ⟨.polynomial 0, [93, 92, 6], ⟨45, true, (178347/500000)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (178347/500000)⟩, ⟨38, true, (39909/125000)⟩, ⟨13, true, (70951/250000)⟩, ⟨28, true, (32003/100000)⟩, ⟨27, true, (13403/100000)⟩, ⟨378, true, (128457/1000000)⟩, ⟨568, true, (182107/1000000)⟩, ⟨456, true, (85347/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨45, true, (178347/500000)⟩, ⟨38, true, (39909/125000)⟩, ⟨13, true, (70951/250000)⟩, ⟨28, true, (32003/100000)⟩, ⟨27, true, (13403/100000)⟩, ⟨378, true, (128457/1000000)⟩, ⟨568, true, (182107/1000000)⟩, ⟨456, true, (85347/500000)⟩, ⟨678, true, (99257/1000000)⟩, ⟨147, true, (2439/12500)⟩, ⟨468, true, (97387/1000000)⟩, ⟨467, true, (16251/125000)⟩, ⟨457, true, (179623/1000000)⟩, ⟨358, true, (6259/50000)⟩, ⟨18, true, (152871/500000)⟩, ⟨57, true, (4709/15625)⟩, ⟨178, true, (69621/500000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨368, false, (51451/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 23, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [59, 55, 6], ⟨58, true, (368107/1000000)⟩⟩, ⟨.polynomial 30, [52, 50, 13], ⟨245, true, (365623/1000000)⟩⟩, ⟨.polynomial 31, [53, 23, 11], ⟨124, true, (224459/500000)⟩⟩, ⟨.polynomial 46, [54, 51, 14], ⟨246, true, (39501/125000)⟩⟩, ⟨.polynomial 32, [49, 44, 15], ⟨346, true, (39501/125000)⟩⟩, ⟨.polynomial 33, [46, 10, 21], ⟨138, true, (360699/1000000)⟩⟩, ⟨.polynomial 34, [46, 11, 14], ⟨368, true, (160357/500000)⟩⟩, ⟨.polynomial 2, [50, 0, 20, 49, 30], ⟨356, true, (107071/500000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (107071/500000)⟩, ⟨368, true, (160357/500000)⟩, ⟨138, true, (360699/1000000)⟩, ⟨346, true, (39501/125000)⟩, ⟨246, true, (39501/125000)⟩, ⟨124, true, (224459/500000)⟩, ⟨245, true, (365623/1000000)⟩, ⟨58, true, (368107/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [68, 0, 67, 3, 30], ⟨36, true, (3913/40000)⟩⟩, ⟨.polynomial 36, [10, 47, 8, 53, 33], ⟨48, true, (111063/1000000)⟩⟩, ⟨.polynomial 44, [56, 69, 52, 10, 5, 27, 40], ⟨146, true, (124767/1000000)⟩⟩, ⟨.polynomial 45, [53, 10, 4, 28, 5, 70, 41], ⟨168, true, (749/6250)⟩⟩, ⟨.polynomial 8, [27, 62, 66, 10, 11, 63, 44], ⟨578, true, (69757/500000)⟩⟩, ⟨.polynomial 9, [70, 63, 67, 10, 27, 64, 45], ⟨178, true, (139319/1000000)⟩⟩, ⟨.polynomial 38, [16, 61, 55, 17, 71, 66, 39], ⟨37, true, (4891/50000)⟩⟩, ⟨.polynomial 13, [74, 56, 71, 58, 30, 57, 44], ⟨567, true, (115377/1000000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (115377/1000000)⟩, ⟨37, true, (4891/50000)⟩, ⟨178, true, (139319/1000000)⟩, ⟨578, true, (69757/500000)⟩, ⟨168, true, (749/6250)⟩, ⟨146, true, (124767/1000000)⟩, ⟨48, true, (111063/1000000)⟩, ⟨36, true, (3913/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [7, 74, 58], ⟨13, true, (11353/40000)⟩⟩, ⟨.polynomial 17, [77, 75, 6], ⟨14, true, (310767/1000000)⟩⟩, ⟨.polynomial 19, [77, 74, 2], ⟨57, true, (301377/1000000)⟩⟩, ⟨.polynomial 41, [77, 74, 7], ⟨18, true, (3823/12500)⟩⟩, ⟨.polynomial 43, [13, 38], ⟨358, true, (6261/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [52, 68, 75, 25, 21, 19, 59], ⟨457, true, (35931/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [53, 69, 76, 26, 82, 18, 32], ⟨467, true, (65027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 15, 82, 14, 13, 67, 61], ⟨468, true, (97413/1000000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (97413/1000000)⟩, ⟨467, true, (65027/500000)⟩, ⟨457, true, (35931/200000)⟩, ⟨358, true, (6261/50000)⟩, ⟨18, true, (3823/12500)⟩, ⟨57, true, (301377/1000000)⟩, ⟨14, true, (310767/1000000)⟩, ⟨13, true, (11353/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [52, 29, 78, 9, 53, 50], ⟨17, false, (71239/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [53, 30, 79, 10, 7, 71, 62], ⟨147, true, (195149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [53, 33, 85, 86, 80, 62, 13], ⟨678, true, (99269/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [2, 60, 83, 85, 27, 66, 5], ⟨456, true, (1067/6250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [3, 61, 84, 86, 27, 63, 15], ⟨568, true, (91129/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [49, 6, 77, 80, 81, 73, 22], ⟨378, true, (128473/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [49, 3, 0, 70, 92, 91, 33], ⟨27, true, (33509/250000)⟩⟩, ⟨.polynomial 24, [0, 85, 78], ⟨28, true, (80009/250000)⟩⟩]
def state28 : List Endpoint := [⟨28, true, (80009/250000)⟩, ⟨27, true, (33509/250000)⟩, ⟨378, true, (128473/1000000)⟩, ⟨568, true, (91129/500000)⟩, ⟨456, true, (1067/6250)⟩, ⟨678, true, (99269/1000000)⟩, ⟨147, true, (195149/1000000)⟩, ⟨17, false, (71239/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨28, true, (80009/250000)⟩, ⟨27, true, (33509/250000)⟩, ⟨378, true, (128473/1000000)⟩, ⟨568, true, (91129/500000)⟩, ⟨456, true, (1067/6250)⟩, ⟨678, true, (99269/1000000)⟩, ⟨147, true, (195149/1000000)⟩, ⟨468, true, (97413/1000000)⟩, ⟨467, true, (65027/500000)⟩, ⟨457, true, (35931/200000)⟩, ⟨358, true, (6261/50000)⟩, ⟨18, true, (3823/12500)⟩, ⟨57, true, (301377/1000000)⟩, ⟨13, true, (11353/40000)⟩, ⟨37, true, (4891/50000)⟩, ⟨178, true, (139319/1000000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨368, false, (51451/100000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [14, 53, 2], ⟨38, true, (319293/1000000)⟩⟩, ⟨.polynomial 0, [60, 59, 5], ⟨45, true, (4459/12500)⟩⟩, ⟨.polynomial 28, [60, 56, 5], ⟨58, true, (184129/500000)⟩⟩, ⟨.polynomial 30, [53, 51, 12], ⟨245, true, (73131/200000)⟩⟩, ⟨.polynomial 31, [54, 24, 10], ⟨124, true, (448947/1000000)⟩⟩, ⟨.polynomial 46, [55, 52, 13], ⟨246, true, (158027/500000)⟩⟩, ⟨.polynomial 32, [50, 45, 14], ⟨346, true, (158027/500000)⟩⟩, ⟨.polynomial 33, [47, 9, 22], ⟨138, true, (45099/125000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (45099/125000)⟩, ⟨346, true, (158027/500000)⟩, ⟨246, true, (158027/500000)⟩, ⟨124, true, (448947/1000000)⟩, ⟨245, true, (73131/200000)⟩, ⟨58, true, (184129/500000)⟩, ⟨45, true, (4459/12500)⟩, ⟨38, true, (319293/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [47, 10, 13], ⟨368, true, (160371/500000)⟩⟩, ⟨.polynomial 2, [51, 0, 19, 50, 31], ⟨356, true, (42833/200000)⟩⟩, ⟨.polynomial 47, [69, 0, 68, 3, 31], ⟨36, true, (48919/500000)⟩⟩, ⟨.polynomial 36, [10, 48, 8, 54, 34], ⟨48, true, (111091/1000000)⟩⟩, ⟨.polynomial 44, [57, 70, 53, 10, 5, 28, 41], ⟨146, true, (4991/40000)⟩⟩, ⟨.polynomial 45, [54, 10, 4, 29, 5, 71, 42], ⟨168, true, (11987/100000)⟩⟩, ⟨.polynomial 8, [26, 63, 67, 10, 11, 64, 45], ⟨578, true, (139539/1000000)⟩⟩, ⟨.polynomial 9, [71, 64, 68, 10, 26, 65, 46], ⟨178, true, (17417/125000)⟩⟩]
def state30 : List Endpoint := [⟨178, true, (17417/125000)⟩, ⟨578, true, (139539/1000000)⟩, ⟨168, true, (11987/100000)⟩, ⟨146, true, (4991/40000)⟩, ⟨48, true, (111091/1000000)⟩, ⟨36, true, (48919/500000)⟩, ⟨356, true, (42833/200000)⟩, ⟨368, true, (160371/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [29, 62, 56, 16, 72, 67, 40], ⟨37, true, (97823/1000000)⟩⟩, ⟨.polynomial 48, [6, 74, 58], ⟨13, true, (141919/500000)⟩⟩, ⟨.polynomial 17, [77, 75, 5], ⟨14, true, (12431/40000)⟩⟩, ⟨.polynomial 41, [76, 73, 5], ⟨18, true, (30587/100000)⟩⟩, ⟨.polynomial 43, [11, 37], ⟨358, true, (125231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [51, 67, 74, 22, 19, 17, 58], ⟨457, true, (35933/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [52, 68, 75, 23, 81, 16, 29], ⟨467, true, (130067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 13, 81, 12, 11, 66, 60], ⟨468, true, (4871/50000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (4871/50000)⟩, ⟨467, true, (130067/1000000)⟩, ⟨457, true, (35933/200000)⟩, ⟨358, true, (125231/1000000)⟩, ⟨18, true, (30587/100000)⟩, ⟨14, true, (12431/40000)⟩, ⟨13, true, (141919/500000)⟩, ⟨37, true, (97823/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [51, 26, 77, 7, 52, 49], ⟨17, false, (569891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [52, 27, 78, 8, 6, 70, 61], ⟨147, true, (195157/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [52, 30, 84, 85, 79, 61, 11], ⟨678, true, (12409/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [2, 59, 82, 84, 25, 65, 5], ⟨456, true, (21341/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [3, 60, 83, 85, 25, 62, 13], ⟨568, true, (182301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [48, 6, 76, 79, 80, 72, 20], ⟨378, true, (128477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [48, 3, 0, 69, 91, 90, 30], ⟨27, true, (134037/1000000)⟩⟩, ⟨.polynomial 24, [0, 84, 77], ⟨28, true, (320037/1000000)⟩⟩]
def state32 : List Endpoint := [⟨28, true, (320037/1000000)⟩, ⟨27, true, (134037/1000000)⟩, ⟨378, true, (128477/1000000)⟩, ⟨568, true, (182301/1000000)⟩, ⟨456, true, (21341/125000)⟩, ⟨678, true, (12409/125000)⟩, ⟨147, true, (195157/1000000)⟩, ⟨17, false, (569891/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨28, true, (320037/1000000)⟩, ⟨27, true, (134037/1000000)⟩, ⟨378, true, (128477/1000000)⟩, ⟨568, true, (182301/1000000)⟩, ⟨456, true, (21341/125000)⟩, ⟨678, true, (12409/125000)⟩, ⟨147, true, (195157/1000000)⟩, ⟨468, true, (4871/50000)⟩, ⟨467, true, (130067/1000000)⟩, ⟨457, true, (35933/200000)⟩, ⟨358, true, (125231/1000000)⟩, ⟨18, true, (30587/100000)⟩, ⟨13, true, (141919/500000)⟩, ⟨37, true, (97823/1000000)⟩, ⟨178, true, (17417/125000)⟩, ⟨57, true, (301377/1000000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 44, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [13, 52, 2], ⟨38, true, (3193/10000)⟩⟩, ⟨.polynomial 0, [59, 58, 5], ⟨45, true, (44591/125000)⟩⟩, ⟨.polynomial 28, [59, 55, 5], ⟨58, true, (368301/1000000)⟩⟩, ⟨.polynomial 30, [52, 50, 12], ⟨245, true, (73133/200000)⟩⟩, ⟨.polynomial 31, [53, 23, 10], ⟨124, true, (89791/200000)⟩⟩, ⟨.polynomial 46, [54, 51, 13], ⟨246, true, (316067/1000000)⟩⟩, ⟨.polynomial 32, [49, 44, 14], ⟨346, true, (316067/1000000)⟩⟩, ⟨.polynomial 33, [46, 9, 21], ⟨138, true, (360813/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (360813/1000000)⟩, ⟨346, true, (316067/1000000)⟩, ⟨246, true, (316067/1000000)⟩, ⟨124, true, (89791/200000)⟩, ⟨245, true, (73133/200000)⟩, ⟨58, true, (368301/1000000)⟩, ⟨45, true, (44591/125000)⟩, ⟨38, true, (3193/10000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [46, 10, 13], ⟨368, true, (320749/1000000)⟩⟩, ⟨.polynomial 49, [68, 1, 21, 59, 35], ⟨123, true, (104159/1000000)⟩⟩, ⟨.polynomial 2, [51, 1, 20, 50, 31], ⟨356, true, (214171/1000000)⟩⟩, ⟨.polynomial 47, [69, 0, 68, 4, 31], ⟨36, true, (97841/1000000)⟩⟩, ⟨.polynomial 36, [11, 48, 9, 54, 34], ⟨48, true, (111099/1000000)⟩⟩, ⟨.polynomial 8, [28, 61, 65, 9, 10, 62, 43], ⟨578, true, (69773/500000)⟩⟩, ⟨.polynomial 9, [69, 62, 66, 9, 25, 63, 44], ⟨178, true, (139341/1000000)⟩⟩, ⟨.polynomial 38, [27, 60, 54, 15, 70, 65, 38], ⟨37, true, (3057/31250)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (3057/31250)⟩, ⟨178, true, (139341/1000000)⟩, ⟨578, true, (69773/500000)⟩, ⟨48, true, (111099/1000000)⟩, ⟨36, true, (97841/1000000)⟩, ⟨356, true, (214171/1000000)⟩, ⟨123, true, (104159/1000000)⟩, ⟨368, true, (320749/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [4, 72, 56], ⟨13, true, (283841/1000000)⟩⟩, ⟨.polynomial 43, [8, 34], ⟨358, true, (62617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [47, 63, 70, 19, 16, 14, 54], ⟨457, true, (44917/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [48, 64, 71, 20, 77, 13, 26], ⟨467, true, (130071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 9, 77, 8, 7, 62, 56], ⟨468, true, (48711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [47, 23, 73, 5, 48, 45], ⟨17, false, (284943/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [47, 26, 79, 80, 74, 56, 8], ⟨678, true, (99273/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [1, 54, 77, 79, 82, 13, 74], ⟨236, true, (94821/1000000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (94821/1000000)⟩, ⟨678, true, (99273/1000000)⟩, ⟨17, false, (284943/500000)⟩, ⟨468, true, (48711/500000)⟩, ⟨467, true, (130071/1000000)⟩, ⟨457, true, (44917/250000)⟩, ⟨358, true, (62617/500000)⟩, ⟨13, true, (283841/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨236, true, (94821/1000000)⟩, ⟨678, true, (99273/1000000)⟩, ⟨17, false, (284943/500000)⟩, ⟨468, true, (48711/500000)⟩, ⟨467, true, (130071/1000000)⟩, ⟨457, true, (44917/250000)⟩, ⟨358, true, (62617/500000)⟩, ⟨13, true, (283841/1000000)⟩, ⟨178, true, (139341/1000000)⟩, ⟨578, true, (69773/500000)⟩, ⟨368, true, (320749/1000000)⟩, ⟨58, true, (368301/1000000)⟩, ⟨45, true, (44591/125000)⟩, ⟨28, true, (320037/1000000)⟩, ⟨27, true, (134037/1000000)⟩, ⟨15, true, (116181/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨456, false, (63/125)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨148, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 21, 22, 24, 25, 40, 42, 43, 44, 45, 47, 50, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [2, 25, 44, 46, 12, 29, 5], ⟨456, true, (17073/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [3, 26, 45, 47, 12, 28, 10], ⟨568, true, (91157/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [18, 6, 40, 42, 43, 36, 12], ⟨378, true, (64239/500000)⟩⟩, ⟨.polynomial 0, [51, 50, 2], ⟨45, true, (35673/100000)⟩⟩, ⟨.polynomial 28, [51, 47, 2], ⟨58, true, (184157/500000)⟩⟩, ⟨.polynomial 46, [45, 43, 9], ⟨246, true, (316071/1000000)⟩⟩, ⟨.polynomial 32, [41, 36, 10], ⟨346, true, (316071/1000000)⟩⟩, ⟨.polynomial 33, [38, 4, 15], ⟨138, true, (360819/1000000)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (360819/1000000)⟩, ⟨346, true, (316071/1000000)⟩, ⟨246, true, (316071/1000000)⟩, ⟨58, true, (184157/500000)⟩, ⟨45, true, (35673/100000)⟩, ⟨378, true, (64239/500000)⟩, ⟨568, true, (91157/500000)⟩, ⟨456, true, (17073/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [38, 5, 9], ⟨368, true, (320751/1000000)⟩⟩, ⟨.polynomial 2, [42, 0, 15, 41, 28], ⟨356, true, (53543/250000)⟩⟩, ⟨.polynomial 47, [58, 0, 57, 3, 28], ⟨36, true, (48921/500000)⟩⟩, ⟨.polynomial 44, [47, 58, 43, 7, 4, 26, 33], ⟨146, true, (124779/1000000)⟩⟩, ⟨.polynomial 45, [44, 7, 3, 27, 4, 59, 34], ⟨168, true, (2997/25000)⟩⟩, ⟨.polynomial 38, [20, 50, 44, 26, 58, 54, 33], ⟨37, true, (3913/40000)⟩⟩, ⟨.polynomial 48, [3, 60, 46], ⟨13, true, (141921/500000)⟩⟩, ⟨.polynomial 17, [63, 61, 3], ⟨14, true, (310779/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (310779/1000000)⟩, ⟨13, true, (141921/500000)⟩, ⟨37, true, (3913/40000)⟩, ⟨168, true, (2997/25000)⟩, ⟨146, true, (124779/1000000)⟩, ⟨36, true, (48921/500000)⟩, ⟨356, true, (53543/250000)⟩, ⟨368, true, (320751/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨14, true, (310779/1000000)⟩, ⟨13, true, (141921/500000)⟩, ⟨37, true, (3913/40000)⟩, ⟨168, true, (2997/25000)⟩, ⟨368, true, (320751/1000000)⟩, ⟨246, true, (316071/1000000)⟩, ⟨378, true, (64239/500000)⟩, ⟨236, true, (94821/1000000)⟩, ⟨678, true, (99273/1000000)⟩, ⟨468, true, (48711/500000)⟩, ⟨27, true, (134037/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 7, 10, 13, 16, 17, 19, 30, 33, 37, 39, 40, 42, 44, 46, 48, 50, 51, 52, 53, 55, 56, 58, 59, 61, 62, 64] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 41, [28, 26, 3], ⟨18, true, (7647/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [14, 23, 26, 11, 30, 6, 10], ⟨467, true, (16259/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [14, 8, 27, 4, 2, 23, 18], ⟨147, true, (4879/25000)⟩⟩, ⟨.polynomial 31, [27, 14, 0], ⟨124, true, (224479/500000)⟩⟩, ⟨.polynomial 32, [24, 21, 2], ⟨346, true, (39509/125000)⟩⟩, ⟨.polynomial 9, [32, 28, 30, 1, 4, 29, 19], ⟨178, true, (139343/1000000)⟩⟩]
def state38 : List Endpoint := [⟨178, true, (139343/1000000)⟩, ⟨346, true, (39509/125000)⟩, ⟨124, true, (224479/500000)⟩, ⟨147, true, (4879/25000)⟩, ⟨467, true, (16259/125000)⟩, ⟨18, true, (7647/25000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-141921/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-94821/1000000),[])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-139343/1000000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-39509/125000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-320751/1000000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-99273/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (141921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((141921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (94821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((94821/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (139343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((139343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (39509/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((39509/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨368, true, (320751/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((320751/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (99273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((99273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(552657/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(501/1000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]

def box0 : Box := [((31/251),(552657/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((447343/1000000),(220/251)), ((31/251),(40279/62500)), ((62963/500000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((631321/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(552657/1000000)⟩, ⟨0,5,true,(447343/1000000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,13,true,(631321/1000000)⟩, ⟨3,7,true,(62963/500000)⟩, ⟨4,6,false,(40279/62500)⟩, ⟨4,7,false,(161721/250000)⟩, ⟨5,8,true,(370523/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(552657/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(607037/1000000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(309651/500000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((631321/1000000),1)]
def cutGroup1 : List Cut := [⟨6,9,false,(625657/1000000)⟩, ⟨7,6,false,(607037/1000000)⟩, ⟨8,7,true,(25367/100000)⟩, ⟨9,9,false,(309651/500000)⟩, ⟨10,5,true,(465879/1000000)⟩, ⟨11,2,true,(529671/1000000)⟩, ⟨11,5,true,(529671/1000000)⟩, ⟨1,10,true,(702049/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨2,13,true,(702049/1000000)⟩, ⟨12,6,false,(501/1000)⟩, ⟨13,9,false,(73099/125000)⟩, ⟨9,9,false,(111089/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAEP hAQR hBEQ hBFP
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hs hstate38


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,0) true, Bracket.fact (4,7,1) false, Bracket.fact (7,8,2) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((84784821/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((94571847930853/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((19470485789937/276100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((108392251101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((155864474189/2761000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((222412791/2761000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,7,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8054647689937/276100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (4,7,1) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (143760367/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52700224117/63001000000)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (143760367/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((143760367/251000000))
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
    cap_seed hs (0,3,4) true (52700224117/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52700224117/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (342340525661/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((342340525661/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5186525225883/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5186525225883/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 4 0 5 7 8
def clause : Clause := [[(-1,[57, 248]), (1,[578, 24]), (-1,[78, 245]), (-1,[58, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (3,8,4,5,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 52, 59, 54, 6], ⟨36, true, (101679/1000000)⟩⟩, ⟨.polynomial 1, [60, 28, 57, 32, 12], ⟨358, true, (93613/1000000)⟩⟩, ⟨.polynomial 2, [28, 23, 0, 27, 2], ⟨356, true, (94743/500000)⟩⟩, ⟨.polynomial 3, [59, 22, 53, 30, 4], ⟨48, true, (19549/200000)⟩⟩, ⟨.polynomial 4, [44, 46, 38, 0, 41, 54, 16], ⟨457, true, (53887/500000)⟩⟩, ⟨.polynomial 5, [35, 48, 30, 58, 34, 51, 12], ⟨146, true, (55147/500000)⟩⟩, ⟨.polynomial 6, [57, 42, 48, 46, 56, 43, 21], ⟨578, true, (112813/1000000)⟩⟩, ⟨.polynomial 7, [55, 43, 49, 46, 54, 44, 22], ⟨178, true, (138433/1000000)⟩⟩]
def state0 : List Endpoint := [⟨178, true, (138433/1000000)⟩, ⟨578, true, (112813/1000000)⟩, ⟨146, true, (55147/500000)⟩, ⟨457, true, (53887/500000)⟩, ⟨48, true, (19549/200000)⟩, ⟨356, true, (94743/500000)⟩, ⟨358, true, (93613/1000000)⟩, ⟨36, true, (101679/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 33, 60, 38, 62, 34, 17], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 9, [27, 67, 51, 39, 5, 33, 9], ⟨47, true, (54867/500000)⟩⟩, ⟨.polynomial 10, [62, 34, 55, 36, 61, 35, 19], ⟨567, true, (14257/125000)⟩⟩, ⟨.polynomial 11, [63, 34, 55, 37, 61, 36, 20], ⟨568, true, (28053/200000)⟩⟩, ⟨.polynomial 12, [69, 2, 40], ⟨34, true, (147867/500000)⟩⟩, ⟨.polynomial 13, [67, 65, 4], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 14, [66, 59, 3], ⟨57, true, (37507/125000)⟩⟩, ⟨.polynomial 15, [67, 59, 3], ⟨58, true, (65253/200000)⟩⟩]
def state1 : List Endpoint := [⟨58, true, (65253/200000)⟩, ⟨57, true, (37507/125000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (147867/500000)⟩, ⟨568, true, (28053/200000)⟩, ⟨567, true, (14257/125000)⟩, ⟨47, true, (54867/500000)⟩, ⟨456, true, (40647/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 50, 11], ⟨245, true, (146887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [31, 52, 69, 80, 32, 20], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [32, 53, 70, 81, 14, 54, 37], ⟨468, true, (93639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [31, 51, 61, 81, 32, 23], ⟨17, false, (144177/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [32, 52, 62, 82, 6, 3, 39], ⟨457, true, (42001/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [33, 53, 63, 83, 75, 59, 2], ⟨467, true, (61837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [32, 19, 74, 21, 30, 23], ⟨368, false, (253563/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [29, 14, 75, 77, 10, 82], ⟨36, true, (10341/100000)⟩⟩]
def state2 : List Endpoint := [⟨36, true, (10341/100000)⟩, ⟨368, false, (253563/500000)⟩, ⟨467, true, (61837/500000)⟩, ⟨457, true, (42001/250000)⟩, ⟨17, false, (144177/250000)⟩, ⟨468, true, (93639/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨245, true, (146887/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [30, 15, 76, 78, 34, 55], ⟨356, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [30, 19, 74, 79, 67, 43, 17], ⟨678, true, (98611/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [6, 42, 71, 75, 12, 46, 5], ⟨456, true, (83489/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [7, 43, 72, 76, 11, 44, 20], ⟨568, true, (163619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [10, 6, 61, 65, 69, 55, 49], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 3, 0, 51, 93, 92, 90], ⟨27, true, (127109/1000000)⟩⟩, ⟨.polynomial 17, [0, 72, 62], ⟨28, true, (313109/1000000)⟩⟩, ⟨.polynomial 18, [7, 80, 56], ⟨13, true, (28941/100000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (28941/100000)⟩, ⟨28, true, (313109/1000000)⟩, ⟨27, true, (127109/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, true, (163619/1000000)⟩, ⟨456, true, (83489/500000)⟩, ⟨678, true, (98611/1000000)⟩, ⟨356, false, (77947/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (28941/100000)⟩, ⟨28, true, (313109/1000000)⟩, ⟨27, true, (127109/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨568, true, (163619/1000000)⟩, ⟨456, true, (83489/500000)⟩, ⟨678, true, (98611/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨36, true, (10341/100000)⟩, ⟨467, true, (61837/500000)⟩, ⟨457, true, (42001/250000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, true, (37507/125000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (143760367/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52700224117/63001000000)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 17, 32, 33, 34, 36, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 73, 74, 76, 77, 80, 81, 84, 86, 89, 91, 95, 96] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [51, 44, 3], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 20, [51, 50, 6], ⟨45, true, (176489/500000)⟩⟩, ⟨.polynomial 21, [51, 47, 6], ⟨58, true, (349619/1000000)⟩⟩, ⟨.polynomial 22, [45, 42, 13], ⟨245, true, (88501/250000)⟩⟩, ⟨.polynomial 23, [46, 42, 13], ⟨246, true, (154837/500000)⟩⟩, ⟨.polynomial 24, [34, 8, 11], ⟨368, true, (62717/200000)⟩⟩, ⟨.polynomial 1, [58, 39, 5, 42, 27], ⟨358, true, (97891/1000000)⟩⟩, ⟨.polynomial 2, [39, 1, 0, 38, 20], ⟨356, true, (211987/1000000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (211987/1000000)⟩, ⟨358, true, (97891/1000000)⟩, ⟨368, true, (62717/200000)⟩, ⟨246, true, (154837/500000)⟩, ⟨245, true, (88501/250000)⟩, ⟨58, true, (349619/1000000)⟩, ⟨45, true, (176489/500000)⟩, ⟨38, true, (153987/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 3, [7, 36, 5, 41, 22], ⟨48, true, (115191/1000000)⟩⟩, ⟨.polynomial 6, [21, 50, 53, 5, 6, 51, 33], ⟨578, true, (67639/500000)⟩⟩, ⟨.polynomial 25, [10, 47, 40, 11, 57, 53, 25], ⟨37, true, (48837/500000)⟩⟩, ⟨.polynomial 8, [9, 42, 60, 46, 61, 43, 30], ⟨456, true, (43253/250000)⟩⟩, ⟨.polynomial 9, [39, 12, 56, 47, 3, 42, 25], ⟨47, true, (113489/1000000)⟩⟩, ⟨.polynomial 10, [62, 43, 59, 45, 25, 44, 32], ⟨567, true, (117023/1000000)⟩⟩, ⟨.polynomial 12, [3, 1, 48], ⟨34, true, (304163/1000000)⟩⟩, ⟨.polynomial 26, [4, 59, 18], ⟨38, true, (39081/125000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (39081/125000)⟩, ⟨34, true, (304163/1000000)⟩, ⟨567, true, (117023/1000000)⟩, ⟨47, true, (113489/1000000)⟩, ⟨456, true, (43253/250000)⟩, ⟨37, true, (48837/500000)⟩, ⟨578, true, (67639/500000)⟩, ⟨48, true, (115191/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 13, [66, 65, 4], ⟨45, true, (89753/250000)⟩⟩, ⟨.polynomial 14, [66, 63, 3], ⟨57, true, (303023/1000000)⟩⟩, ⟨.polynomial 27, [12, 25], ⟨358, true, (122437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [43, 61, 6, 21, 3, 62, 52], ⟨378, true, (30651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [43, 60, 69, 73, 11, 61, 48], ⟨468, true, (9599/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [43, 58, 65, 23, 4, 17, 49], ⟨457, true, (179617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [44, 59, 66, 24, 72, 17, 1], ⟨467, true, (64641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [43, 15, 72, 31, 41, 37], ⟨368, false, (507043/1000000)⟩⟩]
def state6 : List Endpoint := [⟨368, false, (507043/1000000)⟩, ⟨467, true, (64641/500000)⟩, ⟨457, true, (179617/1000000)⟩, ⟨468, true, (9599/100000)⟩, ⟨378, true, (30651/250000)⟩, ⟨358, true, (122437/1000000)⟩, ⟨57, true, (303023/1000000)⟩, ⟨45, true, (89753/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 16, 73, 32, 15, 57, 52], ⟨468, true, (98367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [43, 5, 69, 14, 44, 41], ⟨17, false, (288351/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [43, 14, 75, 76, 11, 78], ⟨36, true, (52273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [44, 15, 76, 77, 71, 54, 17], ⟨678, true, (49349/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [2, 53, 74, 76, 25, 54, 18], ⟨568, true, (36521/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [40, 6, 67, 71, 72, 62, 23], ⟨378, true, (63681/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 2, 0, 59, 84, 83, 31], ⟨27, true, (133371/1000000)⟩⟩, ⟨.polynomial 17, [0, 75, 68], ⟨28, true, (319371/1000000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (319371/1000000)⟩, ⟨27, true, (133371/1000000)⟩, ⟨378, true, (63681/500000)⟩, ⟨568, true, (36521/200000)⟩, ⟨678, true, (49349/500000)⟩, ⟨36, true, (52273/500000)⟩, ⟨17, false, (288351/500000)⟩, ⟨468, true, (98367/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨28, true, (319371/1000000)⟩, ⟨27, true, (133371/1000000)⟩, ⟨378, true, (63681/500000)⟩, ⟨568, true, (36521/200000)⟩, ⟨678, true, (49349/500000)⟩, ⟨36, true, (52273/500000)⟩, ⟨468, true, (98367/1000000)⟩, ⟨467, true, (64641/500000)⟩, ⟨457, true, (179617/1000000)⟩, ⟨358, true, (122437/1000000)⟩, ⟨57, true, (303023/1000000)⟩, ⟨45, true, (89753/250000)⟩, ⟨37, true, (48837/500000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (143760367/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 9, 10, 13, 14, 15, 21, 39, 43, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [5, 46, 31], ⟨13, true, (145273/500000)⟩⟩, ⟨.polynomial 19, [13, 43, 3], ⟨38, true, (79509/250000)⟩⟩, ⟨.polynomial 21, [49, 45, 5], ⟨58, true, (73721/200000)⟩⟩, ⟨.polynomial 22, [43, 41, 11], ⟨245, true, (365617/1000000)⟩⟩, ⟨.polynomial 23, [44, 41, 11], ⟨246, true, (157641/500000)⟩⟩, ⟨.polynomial 24, [34, 7, 9], ⟨368, true, (15953/50000)⟩⟩, ⟨.polynomial 2, [38, 0, 15, 37, 21], ⟨356, true, (109383/500000)⟩⟩, ⟨.polynomial 3, [5, 35, 4, 40, 23], ⟨48, true, (120279/1000000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (120279/1000000)⟩, ⟨356, true, (109383/500000)⟩, ⟨368, true, (15953/50000)⟩, ⟨246, true, (157641/500000)⟩, ⟨245, true, (365617/1000000)⟩, ⟨58, true, (73721/200000)⟩, ⟨38, true, (79509/250000)⟩, ⟨13, true, (145273/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [18, 47, 50, 4, 5, 48, 32], ⟨578, true, (69901/500000)⟩⟩, ⟨.polynomial 25, [8, 45, 39, 9, 54, 50, 26], ⟨37, true, (49247/500000)⟩⟩, ⟨.polynomial 8, [21, 41, 57, 45, 58, 42, 31], ⟨456, true, (173863/1000000)⟩⟩, ⟨.polynomial 9, [38, 10, 53, 46, 3, 41, 26], ⟨47, true, (14291/125000)⟩⟩, ⟨.polynomial 10, [59, 42, 56, 44, 22, 43, 33], ⟨567, true, (117441/1000000)⟩⟩, ⟨.polynomial 12, [3, 1, 47], ⟨34, true, (152911/500000)⟩⟩, ⟨.polynomial 13, [62, 61, 3], ⟨45, true, (359863/1000000)⟩⟩, ⟨.polynomial 14, [62, 59, 2], ⟨57, true, (303441/1000000)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (303441/1000000)⟩, ⟨45, true, (359863/1000000)⟩, ⟨34, true, (152911/500000)⟩, ⟨567, true, (117441/1000000)⟩, ⟨47, true, (14291/125000)⟩, ⟨456, true, (173863/1000000)⟩, ⟨37, true, (49247/500000)⟩, ⟨578, true, (69901/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [10, 29], ⟨358, true, (62287/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [40, 53, 59, 18, 2, 13, 45], ⟨457, true, (36333/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [41, 54, 60, 19, 66, 13, 24], ⟨467, true, (130797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [41, 12, 66, 24, 39, 35], ⟨368, false, (506989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [42, 13, 67, 25, 12, 53, 48], ⟨468, true, (3119/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [41, 23, 63, 11, 42, 39], ⟨17, false, (570447/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [41, 11, 69, 70, 8, 71], ⟨36, true, (104769/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [42, 12, 70, 71, 65, 50, 14], ⟨678, true, (24827/250000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (24827/250000)⟩, ⟨36, true, (104769/1000000)⟩, ⟨17, false, (570447/1000000)⟩, ⟨468, true, (3119/31250)⟩, ⟨368, false, (506989/1000000)⟩, ⟨467, true, (130797/1000000)⟩, ⟨457, true, (36333/200000)⟩, ⟨358, true, (62287/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [2, 49, 68, 70, 21, 50, 15], ⟨568, true, (47317/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [39, 6, 62, 65, 66, 58, 19], ⟨378, true, (25643/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 2, 0, 55, 77, 76, 26], ⟨27, true, (33631/250000)⟩⟩, ⟨.polynomial 17, [0, 69, 63], ⟨28, true, (80131/250000)⟩⟩, ⟨.polynomial 18, [5, 74, 59], ⟨13, true, (290769/1000000)⟩⟩, ⟨.polynomial 19, [19, 71, 3], ⟨38, true, (319709/1000000)⟩⟩, ⟨.polynomial 21, [77, 73, 5], ⟨58, true, (93817/250000)⟩⟩, ⟨.polynomial 22, [71, 69, 13], ⟨245, true, (73533/200000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (73533/200000)⟩, ⟨58, true, (93817/250000)⟩, ⟨38, true, (319709/1000000)⟩, ⟨13, true, (290769/1000000)⟩, ⟨28, true, (80131/250000)⟩, ⟨27, true, (33631/250000)⟩, ⟨378, true, (25643/200000)⟩, ⟨568, true, (47317/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [72, 69, 13], ⟨246, true, (316797/1000000)⟩⟩, ⟨.polynomial 24, [62, 7, 9], ⟨368, true, (320523/1000000)⟩⟩, ⟨.polynomial 2, [66, 0, 17, 65, 49], ⟨356, true, (109991/500000)⟩⟩, ⟨.polynomial 3, [5, 63, 4, 68, 51], ⟨48, true, (121739/1000000)⟩⟩, ⟨.polynomial 6, [20, 75, 78, 4, 5, 76, 60], ⟨578, true, (141033/1000000)⟩⟩, ⟨.polynomial 25, [8, 73, 67, 9, 82, 78, 54], ⟨37, true, (49323/500000)⟩⟩, ⟨.polynomial 8, [23, 69, 85, 73, 86, 70, 59], ⟨456, true, (86991/500000)⟩⟩, ⟨.polynomial 9, [66, 10, 81, 74, 3, 69, 54], ⟨47, true, (22911/200000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (22911/200000)⟩, ⟨456, true, (86991/500000)⟩, ⟨37, true, (49323/500000)⟩, ⟨578, true, (141033/1000000)⟩, ⟨48, true, (121739/1000000)⟩, ⟨356, true, (109991/500000)⟩, ⟨368, true, (320523/1000000)⟩, ⟨246, true, (316797/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (22911/200000)⟩, ⟨456, true, (86991/500000)⟩, ⟨37, true, (49323/500000)⟩, ⟨578, true, (141033/1000000)⟩, ⟨48, true, (121739/1000000)⟩, ⟨356, true, (109991/500000)⟩, ⟨368, true, (320523/1000000)⟩, ⟨246, true, (316797/1000000)⟩, ⟨245, true, (73533/200000)⟩, ⟨58, true, (93817/250000)⟩, ⟨28, true, (80131/250000)⟩, ⟨27, true, (33631/250000)⟩, ⟨378, true, (25643/200000)⟩, ⟨36, true, (104769/1000000)⟩, ⟨468, true, (3119/31250)⟩, ⟨57, true, (303441/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (143760367/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 19, 24, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [50, 33, 47, 35, 15, 34, 24], ⟨567, true, (47/400)⟩⟩, ⟨.polynomial 12, [3, 1, 38], ⟨34, true, (306201/1000000)⟩⟩, ⟨.polynomial 13, [53, 52, 3], ⟨45, true, (179991/500000)⟩⟩, ⟨.polynomial 14, [53, 50, 2], ⟨57, true, (607/2000)⟩⟩, ⟨.polynomial 27, [10, 20], ⟨358, true, (62573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [31, 44, 50, 16, 2, 13, 36], ⟨457, true, (182021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [32, 45, 51, 17, 57, 13, 20], ⟨467, true, (657/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [32, 12, 57, 20, 30, 26], ⟨368, false, (253489/500000)⟩⟩]
def state13 : List Endpoint := [⟨368, false, (253489/500000)⟩, ⟨467, true, (657/5000)⟩, ⟨457, true, (182021/1000000)⟩, ⟨358, true, (62573/500000)⟩, ⟨57, true, (607/2000)⟩, ⟨45, true, (179991/500000)⟩, ⟨34, true, (306201/1000000)⟩, ⟨567, true, (47/400)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [33, 13, 58, 21, 12, 44, 39], ⟨468, true, (25053/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [32, 21, 54, 11, 33, 30], ⟨17, false, (22773/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [32, 11, 60, 61, 8, 62], ⟨36, true, (5241/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [33, 12, 61, 62, 56, 41, 14], ⟨678, true, (49737/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [2, 40, 59, 61, 21, 41, 15], ⟨568, true, (191283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [30, 6, 53, 56, 57, 49, 19], ⟨378, true, (128443/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 2, 0, 46, 68, 67, 24], ⟨27, true, (8421/62500)⟩⟩, ⟨.polynomial 17, [0, 60, 54], ⟨28, true, (10023/31250)⟩⟩]
def state14 : List Endpoint := [⟨28, true, (10023/31250)⟩, ⟨27, true, (8421/62500)⟩, ⟨378, true, (128443/1000000)⟩, ⟨568, true, (191283/1000000)⟩, ⟨678, true, (49737/500000)⟩, ⟨36, true, (5241/50000)⟩, ⟨17, false, (22773/40000)⟩, ⟨468, true, (25053/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [5, 65, 50], ⟨13, true, (14541/50000)⟩⟩, ⟨.polynomial 19, [19, 62, 3], ⟨38, true, (320089/1000000)⟩⟩, ⟨.polynomial 21, [68, 64, 5], ⟨58, true, (377283/1000000)⟩⟩, ⟨.polynomial 22, [62, 60, 13], ⟨245, true, (368021/1000000)⟩⟩, ⟨.polynomial 23, [63, 60, 13], ⟨246, true, (1587/5000)⟩⟩, ⟨.polynomial 24, [53, 7, 9], ⟨368, true, (320917/1000000)⟩⟩, ⟨.polynomial 2, [57, 0, 17, 56, 40], ⟨356, true, (220309/1000000)⟩⟩, ⟨.polynomial 3, [5, 54, 4, 59, 42], ⟨48, true, (122159/1000000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (122159/1000000)⟩, ⟨356, true, (220309/1000000)⟩, ⟨368, true, (320917/1000000)⟩, ⟨246, true, (1587/5000)⟩, ⟨245, true, (368021/1000000)⟩, ⟨58, true, (377283/1000000)⟩, ⟨38, true, (320089/1000000)⟩, ⟨13, true, (14541/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [20, 66, 69, 4, 5, 67, 51], ⟨578, true, (1767/12500)⟩⟩, ⟨.polynomial 25, [8, 64, 58, 9, 73, 69, 45], ⟨37, true, (24669/250000)⟩⟩, ⟨.polynomial 8, [23, 60, 76, 64, 77, 61, 50], ⟨456, true, (173999/1000000)⟩⟩, ⟨.polynomial 9, [57, 10, 72, 65, 3, 60, 45], ⟨47, true, (57309/500000)⟩⟩, ⟨.polynomial 10, [78, 61, 75, 63, 24, 62, 52], ⟨567, true, (29377/250000)⟩⟩, ⟨.polynomial 12, [3, 1, 66], ⟨34, true, (153147/500000)⟩⟩, ⟨.polynomial 13, [81, 80, 3], ⟨45, true, (359999/1000000)⟩⟩, ⟨.polynomial 14, [81, 78, 2], ⟨57, true, (75877/250000)⟩⟩]
def state16 : List Endpoint := [⟨57, true, (75877/250000)⟩, ⟨45, true, (359999/1000000)⟩, ⟨34, true, (153147/500000)⟩, ⟨567, true, (29377/250000)⟩, ⟨47, true, (57309/500000)⟩, ⟨456, true, (173999/1000000)⟩, ⟨37, true, (24669/250000)⟩, ⟨578, true, (1767/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [10, 48], ⟨358, true, (1253/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [59, 72, 78, 18, 2, 13, 64], ⟨457, true, (182083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [60, 73, 79, 19, 85, 13, 25], ⟨467, true, (65799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [60, 12, 85, 24, 58, 54], ⟨368, false, (15843/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 13, 86, 25, 12, 72, 67], ⟨468, true, (100329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [60, 23, 82, 11, 61, 58], ⟨17, false, (284513/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 11, 88, 89, 8, 90], ⟨36, true, (104833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [61, 12, 89, 90, 84, 69, 14], ⟨678, true, (49759/500000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (49759/500000)⟩, ⟨36, true, (104833/1000000)⟩, ⟨17, false, (284513/500000)⟩, ⟨468, true, (100329/1000000)⟩, ⟨368, false, (15843/31250)⟩, ⟨467, true, (65799/500000)⟩, ⟨457, true, (182083/1000000)⟩, ⟨358, true, (1253/10000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (49759/500000)⟩, ⟨36, true, (104833/1000000)⟩, ⟨17, false, (284513/500000)⟩, ⟨468, true, (100329/1000000)⟩, ⟨368, false, (15843/31250)⟩, ⟨467, true, (65799/500000)⟩, ⟨457, true, (182083/1000000)⟩, ⟨358, true, (1253/10000)⟩, ⟨57, true, (75877/250000)⟩, ⟨45, true, (359999/1000000)⟩, ⟨37, true, (24669/250000)⟩, ⟨578, true, (1767/12500)⟩, ⟨368, true, (320917/1000000)⟩, ⟨58, true, (377283/1000000)⟩, ⟨28, true, (10023/31250)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (143760367/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 18, 21, 24, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [2, 27, 46, 48, 13, 28, 11], ⟨568, true, (191859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [17, 6, 40, 43, 44, 36, 13], ⟨378, true, (16063/125000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 2, 0, 33, 55, 54, 16], ⟨27, true, (16847/125000)⟩⟩, ⟨.polynomial 17, [0, 47, 41], ⟨28, true, (40097/125000)⟩⟩, ⟨.polynomial 18, [5, 52, 37], ⟨13, true, (290833/1000000)⟩⟩, ⟨.polynomial 19, [15, 49, 3], ⟨38, true, (16009/50000)⟩⟩, ⟨.polynomial 21, [55, 51, 5], ⟨58, true, (377859/1000000)⟩⟩, ⟨.polynomial 22, [49, 47, 13], ⟨245, true, (368083/1000000)⟩⟩]
def state18 : List Endpoint := [⟨245, true, (368083/1000000)⟩, ⟨58, true, (377859/1000000)⟩, ⟨38, true, (16009/50000)⟩, ⟨13, true, (290833/1000000)⟩, ⟨28, true, (40097/125000)⟩, ⟨27, true, (16847/125000)⟩, ⟨378, true, (16063/125000)⟩, ⟨568, true, (191859/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [50, 47, 13], ⟨246, true, (158799/500000)⟩⟩, ⟨.polynomial 24, [40, 7, 9], ⟨368, true, (160511/500000)⟩⟩, ⟨.polynomial 2, [44, 0, 17, 43, 27], ⟨356, true, (55099/250000)⟩⟩, ⟨.polynomial 3, [5, 41, 4, 46, 29], ⟨48, true, (30569/250000)⟩⟩, ⟨.polynomial 6, [20, 53, 56, 4, 5, 54, 38], ⟨578, true, (141447/1000000)⟩⟩, ⟨.polynomial 25, [8, 51, 45, 9, 60, 56, 32], ⟨37, true, (98681/1000000)⟩⟩, ⟨.polynomial 8, [23, 47, 63, 51, 64, 48, 37], ⟨456, true, (87001/500000)⟩⟩, ⟨.polynomial 9, [44, 10, 59, 52, 3, 47, 32], ⟨47, true, (28659/250000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (28659/250000)⟩, ⟨456, true, (87001/500000)⟩, ⟨37, true, (98681/1000000)⟩, ⟨578, true, (141447/1000000)⟩, ⟨48, true, (30569/250000)⟩, ⟨356, true, (55099/250000)⟩, ⟨368, true, (160511/500000)⟩, ⟨246, true, (158799/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [65, 48, 62, 50, 24, 49, 39], ⟨567, true, (117509/1000000)⟩⟩, ⟨.polynomial 12, [3, 1, 53], ⟨34, true, (306317/1000000)⟩⟩, ⟨.polynomial 13, [68, 67, 3], ⟨45, true, (180001/500000)⟩⟩, ⟨.polynomial 14, [68, 65, 2], ⟨57, true, (303509/1000000)⟩⟩, ⟨.polynomial 27, [10, 35], ⟨358, true, (125341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [46, 59, 65, 18, 2, 13, 51], ⟨457, true, (182093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [47, 60, 66, 19, 72, 13, 25], ⟨467, true, (131659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [47, 12, 72, 24, 45, 41], ⟨368, false, (20279/40000)⟩⟩]
def state20 : List Endpoint := [⟨368, false, (20279/40000)⟩, ⟨467, true, (131659/1000000)⟩, ⟨457, true, (182093/1000000)⟩, ⟨358, true, (125341/1000000)⟩, ⟨57, true, (303509/1000000)⟩, ⟨45, true, (180001/500000)⟩, ⟨34, true, (306317/1000000)⟩, ⟨567, true, (117509/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 13, 73, 25, 12, 59, 54], ⟨468, true, (100361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [47, 23, 69, 11, 48, 45], ⟨17, false, (113789/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [47, 11, 75, 76, 8, 77], ⟨36, true, (26209/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [48, 12, 76, 77, 71, 56, 14], ⟨678, true, (99529/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [2, 55, 74, 76, 21, 56, 15], ⟨568, true, (192019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [45, 6, 68, 71, 72, 64, 19], ⟨378, true, (128521/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 2, 0, 61, 83, 82, 26], ⟨27, true, (134783/1000000)⟩⟩, ⟨.polynomial 17, [0, 75, 69], ⟨28, true, (320783/1000000)⟩⟩]
def state21 : List Endpoint := [⟨28, true, (320783/1000000)⟩, ⟨27, true, (134783/1000000)⟩, ⟨378, true, (128521/1000000)⟩, ⟨568, true, (192019/1000000)⟩, ⟨678, true, (99529/1000000)⟩, ⟨36, true, (26209/250000)⟩, ⟨17, false, (113789/200000)⟩, ⟨468, true, (100361/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨28, true, (320783/1000000)⟩, ⟨27, true, (134783/1000000)⟩, ⟨378, true, (128521/1000000)⟩, ⟨568, true, (192019/1000000)⟩, ⟨678, true, (99529/1000000)⟩, ⟨36, true, (26209/250000)⟩, ⟨468, true, (100361/1000000)⟩, ⟨368, false, (20279/40000)⟩, ⟨467, true, (131659/1000000)⟩, ⟨457, true, (182093/1000000)⟩, ⟨358, true, (125341/1000000)⟩, ⟨57, true, (303509/1000000)⟩, ⟨45, true, (180001/500000)⟩, ⟨456, true, (87001/500000)⟩, ⟨37, true, (98681/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (143760367/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 18, [5, 47, 32], ⟨13, true, (72709/250000)⟩⟩, ⟨.polynomial 19, [15, 44, 3], ⟨38, true, (160101/500000)⟩⟩, ⟨.polynomial 21, [50, 46, 5], ⟨58, true, (378019/1000000)⟩⟩, ⟨.polynomial 22, [44, 42, 12], ⟨245, true, (368093/1000000)⟩⟩, ⟨.polynomial 23, [45, 42, 12], ⟨246, true, (317659/1000000)⟩⟩, ⟨.polynomial 24, [35, 7, 9], ⟨368, true, (6421/20000)⟩⟩, ⟨.polynomial 2, [39, 0, 16, 38, 22], ⟨356, true, (220419/1000000)⟩⟩, ⟨.polynomial 3, [5, 36, 4, 41, 24], ⟨48, true, (122307/1000000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (122307/1000000)⟩, ⟨356, true, (220419/1000000)⟩, ⟨368, true, (6421/20000)⟩, ⟨246, true, (317659/1000000)⟩, ⟨245, true, (368093/1000000)⟩, ⟨58, true, (378019/1000000)⟩, ⟨38, true, (160101/500000)⟩, ⟨13, true, (72709/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [19, 48, 51, 4, 5, 49, 33], ⟨578, true, (14147/100000)⟩⟩, ⟨.polynomial 25, [8, 46, 40, 9, 55, 51, 27], ⟨37, true, (98683/1000000)⟩⟩, ⟨.polynomial 9, [38, 9, 53, 46, 2, 41, 26], ⟨47, true, (1433/12500)⟩⟩, ⟨.polynomial 12, [1, 0, 46], ⟨34, true, (306323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [36, 49, 55, 13, 24, 8, 41], ⟨457, true, (36419/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [37, 50, 56, 14, 62, 8, 19], ⟨467, true, (32919/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [37, 7, 62, 19, 6, 48, 43], ⟨468, true, (10037/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [36, 17, 58, 5, 37, 34], ⟨17, false, (568923/1000000)⟩⟩]
def state23 : List Endpoint := [⟨17, false, (568923/1000000)⟩, ⟨468, true, (10037/100000)⟩, ⟨467, true, (32919/250000)⟩, ⟨457, true, (36419/200000)⟩, ⟨34, true, (306323/1000000)⟩, ⟨47, true, (1433/12500)⟩, ⟨37, true, (98683/1000000)⟩, ⟨578, true, (14147/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨17, false, (568923/1000000)⟩, ⟨468, true, (10037/100000)⟩, ⟨467, true, (32919/250000)⟩, ⟨457, true, (36419/200000)⟩, ⟨34, true, (306323/1000000)⟩, ⟨578, true, (14147/100000)⟩, ⟨368, true, (6421/20000)⟩, ⟨58, true, (378019/1000000)⟩, ⟨28, true, (320783/1000000)⟩, ⟨368, false, (20279/40000)⟩, ⟨57, true, (303509/1000000)⟩, ⟨456, true, (87001/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (342340525661/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (81401818937/379637500000)⟩, ⟨478, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5186525225883/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 7, 10, 13, 16, 23, 27, 29, 31, 36, 40, 41, 42, 43, 44, 46, 48, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [13, 11, 32, 33, 4, 34], ⟨36, true, (104837/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [14, 12, 33, 34, 29, 19, 6], ⟨678, true, (24883/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,8, true⟩, [2, 18, 32, 33, 9, 19, 7], ⟨568, true, (96031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [15, 5, 26, 29, 30, 24, 9], ⟨378, true, (5141/40000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [13, 2, 0, 23, 40, 39, 12], ⟨27, true, (2106/15625)⟩⟩, ⟨.polynomial 18, [4, 36, 25], ⟨13, true, (290837/1000000)⟩⟩, ⟨.polynomial 21, [38, 35, 3], ⟨58, true, (189031/500000)⟩⟩, ⟨.polynomial 22, [33, 31, 10], ⟨245, true, (73619/200000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (73619/200000)⟩, ⟨58, true, (189031/500000)⟩, ⟨13, true, (290837/1000000)⟩, ⟨27, true, (2106/15625)⟩, ⟨378, true, (5141/40000)⟩, ⟨568, true, (96031/500000)⟩, ⟨678, true, (24883/250000)⟩, ⟨36, true, (104837/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [34, 31, 10], ⟨246, true, (79419/250000)⟩⟩, ⟨.polynomial 24, [28, 5, 7], ⟨368, true, (321057/1000000)⟩⟩, ⟨.polynomial 6, [20, 35, 38, 2, 3, 36, 25], ⟨578, true, (35369/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [25, 33, 39, 6, 44, 2, 12], ⟨467, true, (131681/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,8, false⟩, [25, 23, 44, 45, 40, 30, 1], ⟨678, true, (99533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [25, 1, 36, 39, 40, 34, 3], ⟨378, true, (64263/500000)⟩⟩, ⟨.polynomial 24, [33, 0, 1], ⟨368, true, (321059/1000000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (321059/1000000)⟩, ⟨378, true, (64263/500000)⟩, ⟨678, true, (99533/1000000)⟩, ⟨467, true, (131681/1000000)⟩, ⟨578, true, (35369/250000)⟩, ⟨368, true, (321057/1000000)⟩, ⟨246, true, (79419/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-290837/1000000),[])]
def factor1 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-321059/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (290837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((290837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (321059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((321059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(136169/250000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(100093/200000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(111089/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(136169/250000)⟩, ⟨1,6,false,(100093/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact coordinate_bounds p hbox hs hstate25


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAEP hAQR hBEQ hBFP
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hAQR hBEQ hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRmpppp
