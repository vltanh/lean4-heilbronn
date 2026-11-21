module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the CR/SH route BoundsRpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmmm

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (0,4,6) false, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    have hp : InTriangle (W 7) (W 1) (W 8) (W 9) := ⟨Bracket.read_sound (b := (1,8,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 1) (W 8) (W 9) := by
      intro hq
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (1,8,6) false
    exact h
  let tb18 := (Bracket.fact (1,8,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨124, true, (23343/55000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (-1,[679, 45]), (1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 46, 21], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 0, [9, 54, 47], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [8, 48, 15], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [54, 50, 53, 51, 9], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [56, 47, 54, 48, 12], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [1, 36, 56, 38, 14], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 5, [57, 36, 56, 37, 15], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [60, 25, 53, 31, 5], ⟨16, true, (102863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (102863/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, true, (73633/250000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨69, false, (138099/200000)⟩, ⟨568, false, (100899/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 1, 51, 39, 16], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 8, [60, 27, 55, 3, 16], ⟨568, true, (122091/1000000)⟩⟩, ⟨.polynomial 9, [56, 26, 53, 28, 17], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [58, 4, 54, 33, 11], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 11, [51, 64, 41, 69, 49, 8, 21], ⟨137, true, (19519/125000)⟩⟩, ⟨.polynomial 12, [28, 1, 2, 65, 27, 64, 12], ⟨789, true, (124181/1000000)⟩⟩, ⟨.polynomial 13, [62, 39, 57, 43, 61, 40, 14], ⟨47, true, (71839/500000)⟩⟩, ⟨.polynomial 14, [46, 64, 66, 44, 69, 38, 24], ⟨178, true, (71839/500000)⟩⟩]
def state1 : List Endpoint := [⟨178, true, (71839/500000)⟩, ⟨47, true, (71839/500000)⟩, ⟨789, true, (124181/1000000)⟩, ⟨137, true, (19519/125000)⟩, ⟨59, true, (21567/200000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨568, true, (122091/1000000)⟩, ⟨489, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [30, 64, 11, 34, 61, 0, 16], ⟨67, true, (21923/200000)⟩⟩, ⟨.polynomial 16, [68, 31, 10, 0, 5, 32, 23], ⟨567, true, (98343/1000000)⟩⟩, ⟨.polynomial 17, [70, 7, 62, 38, 69, 32, 15], ⟨578, true, (29447/200000)⟩⟩, ⟨.polynomial 18, [4, 71, 51], ⟨45, true, (164839/500000)⟩⟩, ⟨.polynomial 19, [5, 15, 45], ⟨49, true, (339917/1000000)⟩⟩, ⟨.polynomial 20, [73, 4, 3], ⟨56, true, (150479/500000)⟩⟩, ⟨.polynomial 21, [14, 68, 40], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 22, [6, 69, 38], ⟨78, true, (59123/200000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (59123/200000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨56, true, (150479/500000)⟩, ⟨49, true, (339917/1000000)⟩, ⟨45, true, (164839/500000)⟩, ⟨578, true, (29447/200000)⟩, ⟨567, true, (98343/1000000)⟩, ⟨67, true, (21923/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [7, 19, 38], ⟨69, true, (152927/500000)⟩⟩, ⟨.polynomial 24, [48, 6, 9], ⟨158, true, (383913/1000000)⟩⟩, ⟨.polynomial 25, [10, 43, 12], ⟨189, true, (360859/1000000)⟩⟩, ⟨.polynomial 26, [23], ⟨13, true, (103239/1000000)⟩⟩, ⟨.polynomial 27, [61], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [40, 67, 84, 85, 78, 16, 58], ⟨167, true, (99997/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [39, 62, 82, 15, 42, 35], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [39, 21, 77, 9, 27, 8], ⟨16, true, (110139/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (110139/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨167, true, (99997/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨189, true, (360859/1000000)⟩, ⟨158, true, (383913/1000000)⟩, ⟨69, true, (152927/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [40, 13, 8, 84, 20, 75], ⟨79, true, (55003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [41, 14, 9, 85, 43, 36], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [42, 15, 10, 86, 81, 56, 7], ⟨179, true, (121421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [42, 53, 81, 3, 82, 41], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [43, 54, 82, 4, 16, 69, 67], ⟨456, true, (36301/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [44, 55, 83, 5, 16, 65, 28], ⟨469, true, (2458/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [45, 56, 84, 6, 89, 12], ⟨568, true, (13313/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [46, 57, 85, 7, 82, 12], ⟨689, true, (130283/1000000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (130283/1000000)⟩, ⟨568, true, (13313/100000)⟩, ⟨469, true, (2458/15625)⟩, ⟨456, true, (36301/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨179, true, (121421/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨79, true, (55003/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨689, true, (130283/1000000)⟩, ⟨568, true, (13313/100000)⟩, ⟨469, true, (2458/15625)⟩, ⟨456, true, (36301/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨179, true, (121421/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨79, true, (55003/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨167, true, (99997/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨69, true, (152927/500000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨56, true, (150479/500000)⟩, ⟨45, true, (164839/500000)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (71839/500000)⟩, ⟨789, true, (124181/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨124, true, (23343/55000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨25, true, (556731883/3465055000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 17, 18, 20, 23, 24, 25, 26, 28, 31, 33, 40, 41, 42, 44, 46, 47, 48, 49, 51, 54, 55, 58, 59, 62, 63, 67, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 89, 91, 92, 94, 95, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 32, 7, 16, 15, 3, 40], ⟨457, true, (33949/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [5, 33, 8, 17, 58, 39, 22], ⟨478, true, (30527/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 34, 9, 18, 57, 3, 24], ⟨578, true, (6093/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [30, 3, 15, 55, 32, 23], ⟨56, false, (64177/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [29, 38, 46, 48, 49, 43, 2], ⟨467, true, (15249/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [11, 38, 47, 48, 16, 59, 18], ⟨16, true, (130253/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 43, 45, 5, 64, 20, 0], ⟨67, true, (135389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [31, 44, 46, 6, 64, 62, 20], ⟨78, true, (17419/50000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (17419/50000)⟩, ⟨67, true, (135389/1000000)⟩, ⟨16, true, (130253/1000000)⟩, ⟨467, true, (15249/125000)⟩, ⟨56, false, (64177/100000)⟩, ⟨578, true, (6093/31250)⟩, ⟨478, true, (30527/250000)⟩, ⟨457, true, (33949/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 45, 47, 7, 46, 9, 42], ⟨678, true, (24871/250000)⟩⟩, ⟨.polynomial 28, [27, 65, 8], ⟨45, true, (186237/500000)⟩⟩, ⟨.polynomial 29, [39, 66, 7], ⟨78, false, (588519/1000000)⟩⟩, ⟨.polynomial 30, [5, 63, 45], ⟨18, true, (316253/1000000)⟩⟩, ⟨.polynomial 31, [5, 19, 44], ⟨69, true, (67679/200000)⟩⟩, ⟨.polynomial 1, [40, 65, 0], ⟨689, false, (4451/10000)⟩⟩, ⟨.polynomial 32, [60, 57, 9], ⟨347, true, (38499/125000)⟩⟩, ⟨.polynomial 33, [24, 20, 47], ⟨169, true, (157209/500000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (157209/500000)⟩, ⟨347, true, (38499/125000)⟩, ⟨689, false, (4451/10000)⟩, ⟨69, true, (67679/200000)⟩, ⟨18, true, (316253/1000000)⟩, ⟨78, false, (588519/1000000)⟩, ⟨45, true, (186237/500000)⟩, ⟨678, true, (24871/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [33, 21, 35], ⟨189, true, (2433/6250)⟩⟩, ⟨.polynomial 2, [72, 70, 37, 5, 44], ⟨15, true, (22509/200000)⟩⟩, ⟨.polynomial 3, [74, 69, 38, 10, 47], ⟨79, true, (116497/1000000)⟩⟩, ⟨.polynomial 35, [69, 58, 67, 4, 29], ⟨247, true, (38659/200000)⟩⟩, ⟨.polynomial 5, [75, 60, 40, 61, 50], ⟨589, true, (108073/1000000)⟩⟩, ⟨.polynomial 36, [73, 5, 8, 55, 7], ⟨16, true, (136399/1000000)⟩⟩, ⟨.polynomial 7, [79, 1, 73, 63, 51], ⟨489, true, (108037/1000000)⟩⟩, ⟨.polynomial 37, [78, 14, 75, 20, 12], ⟨568, true, (237/1600)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (237/1600)⟩, ⟨489, true, (108037/1000000)⟩, ⟨16, true, (136399/1000000)⟩, ⟨589, true, (108073/1000000)⟩, ⟨247, true, (38659/200000)⟩, ⟨79, true, (116497/1000000)⟩, ⟨15, true, (22509/200000)⟩, ⟨189, true, (2433/6250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [76, 43, 75, 15, 13], ⟨689, true, (68469/500000)⟩⟩, ⟨.polynomial 10, [78, 4, 76, 61, 48], ⟨59, true, (21621/200000)⟩⟩, ⟨.polynomial 39, [74, 82, 65, 87, 6, 8, 56], ⟨127, true, (110387/1000000)⟩⟩, ⟨.polynomial 11, [74, 83, 66, 87, 12, 9, 57], ⟨137, true, (41161/250000)⟩⟩, ⟨.polynomial 40, [23, 2, 60, 18, 30, 84, 24], ⟨479, true, (97321/1000000)⟩⟩, ⟨.polynomial 12, [20, 3, 4, 85, 61, 84, 25], ⟨789, true, (13717/100000)⟩⟩, ⟨.polynomial 41, [78, 73, 69, 79, 3, 76, 38], ⟨136, true, (48899/500000)⟩⟩, ⟨.polynomial 13, [19, 2, 82, 70, 84, 29, 54], ⟨47, true, (154603/1000000)⟩⟩]
def state8 : List Endpoint := [⟨47, true, (154603/1000000)⟩, ⟨136, true, (48899/500000)⟩, ⟨789, true, (13717/100000)⟩, ⟨479, true, (97321/1000000)⟩, ⟨137, true, (41161/250000)⟩, ⟨127, true, (110387/1000000)⟩, ⟨59, true, (21621/200000)⟩, ⟨689, true, (68469/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨47, true, (154603/1000000)⟩, ⟨136, true, (48899/500000)⟩, ⟨789, true, (13717/100000)⟩, ⟨137, true, (41161/250000)⟩, ⟨59, true, (21621/200000)⟩, ⟨689, true, (68469/500000)⟩, ⟨568, true, (237/1600)⟩, ⟨489, true, (108037/1000000)⟩, ⟨16, true, (136399/1000000)⟩, ⟨589, true, (108073/1000000)⟩, ⟨79, true, (116497/1000000)⟩, ⟨15, true, (22509/200000)⟩, ⟨189, true, (2433/6250)⟩, ⟨347, true, (38499/125000)⟩, ⟨18, true, (316253/1000000)⟩, ⟨78, false, (588519/1000000)⟩, ⟨45, true, (186237/500000)⟩, ⟨678, true, (24871/250000)⟩, ⟨78, true, (17419/50000)⟩, ⟨67, true, (135389/1000000)⟩, ⟨578, true, (6093/31250)⟩, ⟨457, true, (33949/250000)⟩, ⟨179, true, (121421/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 29, 31, 37, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [14, 35, 12, 50, 47, 20, 28], ⟨157, true, (23887/250000)⟩⟩, ⟨.polynomial 14, [41, 49, 50, 39, 52, 0, 32], ⟨178, true, (36177/250000)⟩⟩, ⟨.polynomial 16, [51, 35, 11, 21, 6, 19, 30], ⟨567, true, (513/5000)⟩⟩, ⟨.polynomial 43, [19, 5, 43, 13, 54, 38, 33], ⟨479, true, (20051/200000)⟩⟩, ⟨.polynomial 18, [4, 54, 25], ⟨45, true, (383399/1000000)⟩⟩, ⟨.polynomial 19, [5, 15, 1], ⟨49, true, (74271/200000)⟩⟩, ⟨.polynomial 20, [56, 25, 3], ⟨56, true, (330989/1000000)⟩⟩, ⟨.polynomial 44, [37, 53, 13], ⟨56, false, (63537/100000)⟩⟩]
def state9 : List Endpoint := [⟨56, false, (63537/100000)⟩, ⟨56, true, (330989/1000000)⟩, ⟨49, true, (74271/200000)⟩, ⟨45, true, (383399/1000000)⟩, ⟨479, true, (20051/200000)⟩, ⟨567, true, (513/5000)⟩, ⟨178, true, (36177/250000)⟩, ⟨157, true, (23887/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [16, 54, 42], ⟨18, true, (322399/1000000)⟩⟩, ⟨.polynomial 23, [28, 19, 42], ⟨69, true, (172443/500000)⟩⟩, ⟨.polynomial 45, [56, 38, 15], ⟨69, false, (646557/1000000)⟩⟩, ⟨.polynomial 46, [32, 49, 10], ⟨145, true, (40543/125000)⟩⟩, ⟨.polynomial 47, [50, 8, 34], ⟨149, true, (78669/250000)⟩⟩, ⟨.polynomial 25, [11, 35, 15], ⟨189, true, (403299/1000000)⟩⟩, ⟨.polynomial 26, [25], ⟨13, true, (22509/200000)⟩⟩, ⟨.polynomial 27, [3], ⟨134, false, (84457/125000)⟩⟩]
def state10 : List Endpoint := [⟨134, false, (84457/125000)⟩, ⟨13, true, (22509/200000)⟩, ⟨189, true, (403299/1000000)⟩, ⟨149, true, (78669/250000)⟩, ⟨145, true, (40543/125000)⟩, ⟨69, false, (646557/1000000)⟩, ⟨69, true, (172443/500000)⟩, ⟨18, true, (322399/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [48, 59, 68, 69, 64, 19, 54], ⟨167, true, (50469/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [9, 14, 36, 67, 68, 57, 54], ⟨478, true, (24607/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [48, 38, 36, 68, 22, 63], ⟨79, true, (23321/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [49, 39, 37, 69, 66, 55, 5], ⟨179, true, (31481/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 54, 66, 28, 15, 8, 60], ⟨456, true, (157439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [50, 55, 67, 29, 15, 8, 28], ⟨469, true, (519/3125)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 55, 3, 41, 17, 1, 61], ⟨457, true, (18299/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 56, 4, 42, 72, 29, 32], ⟨578, true, (7983/40000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (7983/40000)⟩, ⟨457, true, (18299/125000)⟩, ⟨469, true, (519/3125)⟩, ⟨456, true, (157439/1000000)⟩, ⟨179, true, (31481/250000)⟩, ⟨79, true, (23321/200000)⟩, ⟨478, true, (24607/200000)⟩, ⟨167, true, (50469/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [39, 41, 70, 43, 73, 0], ⟨568, true, (37213/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [40, 42, 71, 44, 70, 27], ⟨689, true, (13899/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [54, 0, 16, 72, 56, 30], ⟨56, false, (316517/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [53, 61, 68, 28, 40, 65, 9], ⟨467, true, (63117/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [51, 45, 69, 70, 13, 76, 19], ⟨16, true, (34561/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 28, 67, 6, 81, 22, 0], ⟨67, true, (1787/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 29, 68, 7, 81, 79, 21], ⟨78, true, (357091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 30, 69, 8, 58, 15], ⟨347, false, (273663/500000)⟩⟩]
def state12 : List Endpoint := [⟨347, false, (273663/500000)⟩, ⟨78, true, (357091/1000000)⟩, ⟨67, true, (1787/12500)⟩, ⟨16, true, (34561/250000)⟩, ⟨467, true, (63117/500000)⟩, ⟨56, false, (316517/500000)⟩, ⟨689, true, (13899/100000)⟩, ⟨568, true, (37213/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨347, false, (273663/500000)⟩, ⟨78, true, (357091/1000000)⟩, ⟨67, true, (1787/12500)⟩, ⟨16, true, (34561/250000)⟩, ⟨467, true, (63117/500000)⟩, ⟨56, false, (316517/500000)⟩, ⟨568, true, (37213/250000)⟩, ⟨578, true, (7983/40000)⟩, ⟨457, true, (18299/125000)⟩, ⟨469, true, (519/3125)⟩, ⟨179, true, (31481/250000)⟩, ⟨79, true, (23321/200000)⟩, ⟨478, true, (24607/200000)⟩, ⟨167, true, (50469/500000)⟩, ⟨178, true, (36177/250000)⟩, ⟨157, true, (23887/250000)⟩, ⟨47, true, (154603/1000000)⟩, ⟨789, true, (13717/100000)⟩, ⟨59, true, (21621/200000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 30, 31, 32, 34, 36, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [20, 15, 33, 8, 32, 6, 29], ⟨678, true, (12753/125000)⟩⟩, ⟨.polynomial 28, [17, 46, 9], ⟨45, true, (78799/200000)⟩⟩, ⟨.polynomial 29, [27, 47, 9], ⟨78, false, (7299/12500)⟩⟩, ⟨.polynomial 30, [6, 44, 32], ⟨18, true, (81061/250000)⟩⟩, ⟨.polynomial 31, [6, 15, 32], ⟨69, true, (70513/200000)⟩⟩, ⟨.polynomial 1, [28, 46, 0], ⟨689, false, (43093/100000)⟩⟩, ⟨.polynomial 32, [44, 43, 10], ⟨347, true, (156117/500000)⟩⟩, ⟨.polynomial 48, [44, 43, 6], ⟨378, true, (36003/125000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (36003/125000)⟩, ⟨347, true, (156117/500000)⟩, ⟨689, false, (43093/100000)⟩, ⟨69, true, (70513/200000)⟩, ⟨18, true, (81061/250000)⟩, ⟨78, false, (7299/12500)⟩, ⟨45, true, (78799/200000)⟩, ⟨678, true, (12753/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [21, 18, 36], ⟨169, true, (159931/500000)⟩⟩, ⟨.polynomial 34, [23, 19, 26], ⟨189, true, (203901/500000)⟩⟩, ⟨.polynomial 2, [54, 52, 28, 6, 33], ⟨15, true, (28407/250000)⟩⟩, ⟨.polynomial 3, [56, 51, 29, 12, 36], ⟨79, true, (117679/1000000)⟩⟩, ⟨.polynomial 5, [56, 46, 30, 47, 38], ⟨589, true, (108109/1000000)⟩⟩, ⟨.polynomial 36, [54, 4, 8, 42, 7], ⟨16, true, (72559/500000)⟩⟩, ⟨.polynomial 7, [60, 1, 54, 49, 39], ⟨489, true, (108049/1000000)⟩⟩, ⟨.polynomial 37, [59, 14, 56, 22, 12], ⟨568, true, (153043/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (153043/1000000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨16, true, (72559/500000)⟩, ⟨589, true, (108109/1000000)⟩, ⟨79, true, (117679/1000000)⟩, ⟨15, true, (28407/250000)⟩, ⟨189, true, (203901/500000)⟩, ⟨169, true, (159931/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [57, 33, 56, 15, 13], ⟨689, true, (2236/15625)⟩⟩, ⟨.polynomial 10, [59, 4, 57, 48, 36], ⟨59, true, (10811/100000)⟩⟩, ⟨.polynomial 11, [57, 63, 51, 67, 11, 7, 44], ⟨137, true, (82913/500000)⟩⟩, ⟨.polynomial 40, [23, 1, 47, 17, 28, 64, 24], ⟨479, true, (103839/1000000)⟩⟩, ⟨.polynomial 12, [19, 2, 3, 65, 48, 64, 25], ⟨789, true, (140403/1000000)⟩⟩, ⟨.polynomial 13, [17, 1, 61, 54, 63, 33, 40], ⟨47, true, (79459/500000)⟩⟩, ⟨.polynomial 42, [18, 52, 12, 67, 64, 29, 45], ⟨157, true, (98849/1000000)⟩⟩, ⟨.polynomial 14, [58, 66, 67, 56, 69, 0, 49], ⟨178, true, (146043/1000000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (146043/1000000)⟩, ⟨157, true, (98849/1000000)⟩, ⟨47, true, (79459/500000)⟩, ⟨789, true, (140403/1000000)⟩, ⟨479, true, (103839/1000000)⟩, ⟨137, true, (82913/500000)⟩, ⟨59, true, (10811/100000)⟩, ⟨689, true, (2236/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [68, 52, 11, 26, 6, 23, 47], ⟨567, true, (103853/1000000)⟩⟩, ⟨.polynomial 43, [23, 4, 60, 13, 71, 55, 50], ⟨479, true, (52601/500000)⟩⟩, ⟨.polynomial 18, [4, 71, 34], ⟨45, true, (39831/100000)⟩⟩, ⟨.polynomial 19, [5, 15, 1], ⟨49, true, (381799/1000000)⟩⟩, ⟨.polynomial 20, [73, 30, 3], ⟨56, true, (339813/1000000)⟩⟩, ⟨.polynomial 44, [54, 70, 13], ⟨56, false, (157613/250000)⟩⟩, ⟨.polynomial 21, [16, 71, 59], ⟨18, true, (165559/500000)⟩⟩, ⟨.polynomial 23, [33, 19, 59], ⟨69, true, (353639/1000000)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (353639/1000000)⟩, ⟨18, true, (165559/500000)⟩, ⟨56, false, (157613/250000)⟩, ⟨56, true, (339813/1000000)⟩, ⟨49, true, (381799/1000000)⟩, ⟨45, true, (39831/100000)⟩, ⟨479, true, (52601/500000)⟩, ⟨567, true, (103853/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [73, 55, 15], ⟨69, false, (640391/1000000)⟩⟩, ⟨.polynomial 46, [41, 66, 10], ⟨145, true, (338241/1000000)⟩⟩, ⟨.polynomial 47, [67, 8, 44], ⟨149, true, (162063/500000)⟩⟩, ⟨.polynomial 25, [11, 45, 14], ⟨189, true, (41237/100000)⟩⟩, ⟨.polynomial 49, [28, 33], ⟨38, true, (61811/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨134, false, (661759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [65, 76, 85, 86, 81, 19, 71], ⟨167, true, (101069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [9, 14, 41, 84, 85, 74, 71], ⟨478, true, (123639/1000000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (123639/1000000)⟩, ⟨167, true, (101069/1000000)⟩, ⟨134, false, (661759/1000000)⟩, ⟨38, true, (61811/500000)⟩, ⟨189, true, (41237/100000)⟩, ⟨149, true, (162063/500000)⟩, ⟨145, true, (338241/1000000)⟩, ⟨69, false, (640391/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [65, 47, 41, 85, 22, 80], ⟨79, true, (117681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 48, 42, 86, 83, 72, 5], ⟨179, true, (63443/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [66, 71, 83, 28, 15, 8, 77], ⟨456, true, (160997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [67, 72, 84, 29, 15, 8, 28], ⟨469, true, (84273/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 72, 3, 46, 17, 1, 78], ⟨457, true, (149833/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 73, 4, 47, 89, 29, 32], ⟨578, true, (201451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [43, 45, 87, 48, 90, 0], ⟨568, true, (76671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [44, 46, 88, 49, 87, 26], ⟨689, true, (143619/1000000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (143619/1000000)⟩, ⟨568, true, (76671/500000)⟩, ⟨578, true, (201451/1000000)⟩, ⟨457, true, (149833/1000000)⟩, ⟨469, true, (84273/500000)⟩, ⟨456, true, (160997/1000000)⟩, ⟨179, true, (63443/500000)⟩, ⟨79, true, (117681/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨689, true, (143619/1000000)⟩, ⟨568, true, (76671/500000)⟩, ⟨578, true, (201451/1000000)⟩, ⟨457, true, (149833/1000000)⟩, ⟨469, true, (84273/500000)⟩, ⟨179, true, (63443/500000)⟩, ⟨79, true, (117681/1000000)⟩, ⟨478, true, (123639/1000000)⟩, ⟨167, true, (101069/1000000)⟩, ⟨134, false, (661759/1000000)⟩, ⟨38, true, (61811/500000)⟩, ⟨69, true, (353639/1000000)⟩, ⟨18, true, (165559/500000)⟩, ⟨56, true, (339813/1000000)⟩, ⟨567, true, (103853/1000000)⟩, ⟨178, true, (146043/1000000)⟩, ⟨157, true, (98849/1000000)⟩, ⟨47, true, (79459/500000)⟩, ⟨789, true, (140403/1000000)⟩, ⟨137, true, (82913/500000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨16, true, (72559/500000)⟩, ⟨347, true, (156117/500000)⟩, ⟨347, false, (273663/500000)⟩, ⟨467, true, (63117/500000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 16, 17, 19, 23, 24, 25, 26, 27, 29, 30, 33, 34, 41, 48, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [30, 0, 11, 48, 32, 20], ⟨56, false, (125681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [25, 26, 45, 46, 47, 20], ⟨136, true, (25073/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [30, 38, 45, 0, 25, 42, 9], ⟨467, true, (63501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 19, 43, 6, 57, 16, 25], ⟨67, true, (73223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [31, 20, 44, 7, 57, 55, 16], ⟨78, true, (359621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [32, 21, 45, 8, 34, 14], ⟨347, false, (534187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 22, 46, 9, 45, 7, 42], ⟨678, true, (102749/1000000)⟩⟩, ⟨.polynomial 28, [24, 59, 10], ⟨45, true, (401751/1000000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (401751/1000000)⟩, ⟨678, true, (102749/1000000)⟩, ⟨347, false, (534187/1000000)⟩, ⟨78, true, (359621/1000000)⟩, ⟨67, true, (73223/500000)⟩, ⟨467, true, (63501/500000)⟩, ⟨136, true, (25073/250000)⟩, ⟨56, false, (125681/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [60, 4, 22], ⟨56, true, (343299/1000000)⟩⟩, ⟨.polynomial 29, [41, 61, 11], ⟨78, false, (145511/250000)⟩⟩, ⟨.polynomial 31, [6, 16, 45], ⟨69, true, (357127/1000000)⟩⟩, ⟨.polynomial 1, [41, 59, 0], ⟨689, false, (6662/15625)⟩⟩, ⟨.polynomial 32, [57, 56, 9], ⟨347, true, (156501/500000)⟩⟩, ⟨.polynomial 48, [57, 56, 6], ⟨378, true, (288749/1000000)⟩⟩, ⟨.polynomial 33, [22, 19, 49], ⟨169, true, (64191/200000)⟩⟩, ⟨.polynomial 34, [30, 20, 33], ⟨189, true, (103333/250000)⟩⟩]
def state20 : List Endpoint := [⟨189, true, (103333/250000)⟩, ⟨169, true, (64191/200000)⟩, ⟨378, true, (288749/1000000)⟩, ⟨347, true, (156501/500000)⟩, ⟨689, false, (6662/15625)⟩, ⟨69, true, (357127/1000000)⟩, ⟨78, false, (145511/250000)⟩, ⟨56, true, (343299/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [71, 64, 26, 7, 48], ⟨36, true, (23363/250000)⟩⟩, ⟨.polynomial 2, [68, 66, 37, 29, 47], ⟨15, true, (114477/1000000)⟩⟩, ⟨.polynomial 3, [70, 65, 38, 13, 50], ⟨79, true, (117993/1000000)⟩⟩, ⟨.polynomial 5, [70, 60, 39, 61, 52], ⟨589, true, (10811/100000)⟩⟩, ⟨.polynomial 36, [68, 5, 9, 56, 8], ⟨16, true, (2311/15625)⟩⟩, ⟨.polynomial 37, [72, 14, 69, 23, 11], ⟨568, true, (1547/10000)⟩⟩, ⟨.polynomial 38, [70, 40, 69, 15, 12], ⟨689, true, (72473/500000)⟩⟩, ⟨.polynomial 11, [69, 75, 63, 78, 10, 5, 56], ⟨137, true, (83169/500000)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (83169/500000)⟩, ⟨689, true, (72473/500000)⟩, ⟨568, true, (1547/10000)⟩, ⟨16, true, (2311/15625)⟩, ⟨589, true, (10811/100000)⟩, ⟨79, true, (117993/1000000)⟩, ⟨15, true, (114477/1000000)⟩, ⟨36, true, (23363/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [21, 44, 59, 16, 28, 76, 23], ⟨479, true, (106249/1000000)⟩⟩, ⟨.polynomial 12, [18, 45, 2, 77, 60, 76, 24], ⟨789, true, (28367/200000)⟩⟩, ⟨.polynomial 13, [38, 1, 73, 66, 75, 33, 52], ⟨47, true, (16119/100000)⟩⟩, ⟨.polynomial 42, [39, 64, 11, 79, 76, 29, 57], ⟨157, true, (25091/250000)⟩⟩, ⟨.polynomial 14, [70, 78, 79, 68, 81, 0, 61], ⟨178, true, (29331/200000)⟩⟩, ⟨.polynomial 16, [80, 64, 9, 25, 49, 22, 59], ⟨567, true, (104373/1000000)⟩⟩, ⟨.polynomial 43, [22, 4, 72, 11, 83, 67, 62], ⟨479, true, (53567/500000)⟩⟩, ⟨.polynomial 18, [4, 83, 34], ⟨45, true, (404023/1000000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (404023/1000000)⟩, ⟨479, true, (53567/500000)⟩, ⟨567, true, (104373/1000000)⟩, ⟨178, true, (29331/200000)⟩, ⟨157, true, (25091/250000)⟩, ⟨47, true, (16119/100000)⟩, ⟨789, true, (28367/200000)⟩, ⟨479, true, (106249/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 19, [5, 13, 1], ⟨49, true, (386317/1000000)⟩⟩, ⟨.polynomial 20, [85, 29, 3], ⟨56, true, (343819/1000000)⟩⟩, ⟨.polynomial 21, [13, 82, 70], ⟨18, true, (20869/62500)⟩⟩, ⟨.polynomial 23, [31, 16, 70], ⟨69, true, (357439/1000000)⟩⟩, ⟨.polynomial 45, [84, 66, 13], ⟨69, false, (638549/1000000)⟩⟩, ⟨.polynomial 46, [40, 77, 9], ⟨145, true, (343197/1000000)⟩⟩, ⟨.polynomial 47, [78, 7, 43], ⟨149, true, (16351/50000)⟩⟩, ⟨.polynomial 25, [10, 44, 13], ⟨189, true, (25961/62500)⟩⟩]
def state23 : List Endpoint := [⟨189, true, (25961/62500)⟩, ⟨149, true, (16351/50000)⟩, ⟨145, true, (343197/1000000)⟩, ⟨69, false, (638549/1000000)⟩, ⟨69, true, (357439/1000000)⟩, ⟨18, true, (20869/62500)⟩, ⟨56, true, (343819/1000000)⟩, ⟨49, true, (386317/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨189, true, (25961/62500)⟩, ⟨149, true, (16351/50000)⟩, ⟨145, true, (343197/1000000)⟩, ⟨69, false, (638549/1000000)⟩, ⟨69, true, (357439/1000000)⟩, ⟨18, true, (20869/62500)⟩, ⟨56, true, (343819/1000000)⟩, ⟨49, true, (386317/1000000)⟩, ⟨45, true, (404023/1000000)⟩, ⟨567, true, (104373/1000000)⟩, ⟨178, true, (29331/200000)⟩, ⟨157, true, (25091/250000)⟩, ⟨47, true, (16119/100000)⟩, ⟨789, true, (28367/200000)⟩, ⟨137, true, (83169/500000)⟩, ⟨568, true, (1547/10000)⟩, ⟨16, true, (2311/15625)⟩, ⟨589, true, (10811/100000)⟩, ⟨79, true, (117993/1000000)⟩, ⟨36, true, (23363/250000)⟩, ⟨378, true, (288749/1000000)⟩, ⟨347, true, (156501/500000)⟩, ⟨78, false, (145511/250000)⟩, ⟨678, true, (102749/1000000)⟩, ⟨347, false, (534187/1000000)⟩, ⟨78, true, (359621/1000000)⟩, ⟨67, true, (73223/500000)⟩, ⟨467, true, (63501/500000)⟩, ⟨56, false, (125681/200000)⟩, ⟨578, true, (201451/1000000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 26, 27, 30, 33, 34, 35, 36, 37, 39, 42, 60, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [20, 22], ⟨38, true, (62231/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨134, false, (656803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [42, 53, 62, 21, 58, 16, 48], ⟨167, true, (50563/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 12, 29, 61, 62, 51, 48], ⟨478, true, (123893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [42, 33, 29, 62, 59, 48, 4], ⟨179, true, (25441/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [42, 47, 59, 21, 13, 7, 53], ⟨456, true, (32463/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [43, 48, 60, 22, 13, 7, 37], ⟨469, true, (169461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 48, 25, 33, 15, 1, 54], ⟨457, true, (75553/500000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (75553/500000)⟩, ⟨469, true, (169461/1000000)⟩, ⟨456, true, (32463/200000)⟩, ⟨179, true, (25441/200000)⟩, ⟨478, true, (123893/1000000)⟩, ⟨167, true, (50563/500000)⟩, ⟨134, false, (656803/1000000)⟩, ⟨38, true, (62231/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 49, 26, 34, 65, 23, 25], ⟨578, true, (202049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [31, 32, 63, 35, 66, 0], ⟨568, true, (38699/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [32, 33, 64, 36, 63, 23], ⟨689, true, (5807/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [47, 0, 15, 65, 49, 41], ⟨56, false, (626849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [36, 39, 62, 63, 64, 26], ⟨136, true, (1607/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [47, 55, 62, 0, 34, 59, 9], ⟨467, true, (127257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 25, 60, 6, 74, 20, 30], ⟨67, true, (7397/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 26, 61, 7, 74, 72, 20], ⟨78, true, (360467/1000000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (360467/1000000)⟩, ⟨67, true, (7397/50000)⟩, ⟨467, true, (127257/1000000)⟩, ⟨136, true, (1607/15625)⟩, ⟨56, false, (626849/1000000)⟩, ⟨689, true, (5807/40000)⟩, ⟨568, true, (38699/250000)⟩, ⟨578, true, (202049/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 27, 62, 8, 51, 14], ⟨347, false, (264577/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 28, 63, 9, 62, 7, 59], ⟨678, true, (12873/125000)⟩⟩, ⟨.polynomial 28, [30, 76, 10], ⟨45, true, (25331/62500)⟩⟩, ⟨.polynomial 50, [77, 4, 28], ⟨56, true, (345313/1000000)⟩⟩, ⟨.polynomial 29, [58, 78, 11], ⟨78, false, (290723/500000)⟩⟩, ⟨.polynomial 31, [6, 39, 62], ⟨69, true, (358933/1000000)⟩⟩, ⟨.polynomial 1, [58, 76, 0], ⟨689, false, (212281/500000)⟩⟩, ⟨.polynomial 32, [74, 73, 9], ⟨347, true, (313257/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (313257/1000000)⟩, ⟨689, false, (212281/500000)⟩, ⟨69, true, (358933/1000000)⟩, ⟨78, false, (290723/500000)⟩, ⟨56, true, (345313/1000000)⟩, ⟨45, true, (25331/62500)⟩, ⟨678, true, (12873/125000)⟩, ⟨347, false, (264577/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [74, 73, 6], ⟨378, true, (36123/125000)⟩⟩, ⟨.polynomial 33, [22, 20, 66], ⟨169, true, (321331/1000000)⟩⟩, ⟨.polynomial 34, [36, 21, 39], ⟨189, true, (83139/200000)⟩⟩, ⟨.polynomial 51, [88, 81, 26, 7, 65], ⟨36, true, (94067/1000000)⟩⟩, ⟨.polynomial 2, [85, 83, 58, 33, 64], ⟨15, true, (114821/1000000)⟩⟩, ⟨.polynomial 3, [87, 82, 59, 13, 67], ⟨79, true, (118097/1000000)⟩⟩, ⟨.polynomial 36, [84, 4, 8, 72, 7], ⟨16, true, (149011/1000000)⟩⟩, ⟨.polynomial 37, [88, 13, 85, 22, 10], ⟨568, true, (38809/250000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (38809/250000)⟩, ⟨16, true, (149011/1000000)⟩, ⟨79, true, (118097/1000000)⟩, ⟨15, true, (114821/1000000)⟩, ⟨36, true, (94067/1000000)⟩, ⟨189, true, (83139/200000)⟩, ⟨169, true, (321331/1000000)⟩, ⟨378, true, (36123/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨568, true, (38809/250000)⟩, ⟨16, true, (149011/1000000)⟩, ⟨79, true, (118097/1000000)⟩, ⟨15, true, (114821/1000000)⟩, ⟨36, true, (94067/1000000)⟩, ⟨189, true, (83139/200000)⟩, ⟨378, true, (36123/125000)⟩, ⟨347, true, (313257/1000000)⟩, ⟨78, false, (290723/500000)⟩, ⟨45, true, (25331/62500)⟩, ⟨678, true, (12873/125000)⟩, ⟨347, false, (264577/500000)⟩, ⟨78, true, (360467/1000000)⟩, ⟨67, true, (7397/50000)⟩, ⟨467, true, (127257/1000000)⟩, ⟨56, false, (626849/1000000)⟩, ⟨578, true, (202049/1000000)⟩, ⟨457, true, (75553/500000)⟩, ⟨469, true, (169461/1000000)⟩, ⟨179, true, (25441/200000)⟩, ⟨478, true, (123893/1000000)⟩, ⟨18, true, (20869/62500)⟩, ⟨789, true, (28367/200000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 28, 37, 45, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [48, 22, 47, 10, 8], ⟨689, true, (29121/200000)⟩⟩, ⟨.polynomial 11, [47, 53, 41, 56, 8, 4, 34], ⟨137, true, (20817/125000)⟩⟩, ⟨.polynomial 40, [16, 26, 37, 11, 20, 54, 17], ⟨479, true, (107219/1000000)⟩⟩, ⟨.polynomial 12, [13, 27, 2, 55, 38, 54, 18], ⟨789, true, (5693/40000)⟩⟩, ⟨.polynomial 13, [25, 1, 51, 44, 53, 24, 30], ⟨47, true, (162123/1000000)⟩⟩, ⟨.polynomial 42, [26, 42, 10, 57, 54, 21, 35], ⟨157, true, (50487/500000)⟩⟩, ⟨.polynomial 14, [48, 56, 57, 46, 59, 0, 39], ⟨178, true, (73451/500000)⟩⟩, ⟨.polynomial 16, [58, 42, 30, 20, 31, 17, 37], ⟨567, true, (52293/500000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (52293/500000)⟩, ⟨178, true, (73451/500000)⟩, ⟨157, true, (50487/500000)⟩, ⟨47, true, (162123/1000000)⟩, ⟨789, true, (5693/40000)⟩, ⟨479, true, (107219/1000000)⟩, ⟨137, true, (20817/125000)⟩, ⟨689, true, (29121/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [17, 4, 50, 10, 61, 45, 40], ⟨479, true, (21589/200000)⟩⟩, ⟨.polynomial 18, [4, 61, 26], ⟨45, true, (406229/1000000)⟩⟩, ⟨.polynomial 20, [62, 23, 2], ⟨56, true, (172763/500000)⟩⟩, ⟨.polynomial 21, [12, 59, 47], ⟨18, true, (335011/1000000)⟩⟩, ⟨.polynomial 23, [25, 14, 47], ⟨69, true, (359037/1000000)⟩⟩, ⟨.polynomial 45, [61, 43, 12], ⟨69, false, (63789/100000)⟩⟩, ⟨.polynomial 46, [31, 54, 8], ⟨145, true, (8627/25000)⟩⟩, ⟨.polynomial 25, [8, 34, 11], ⟨189, true, (26027/62500)⟩⟩]
def state29 : List Endpoint := [⟨189, true, (26027/62500)⟩, ⟨145, true, (8627/25000)⟩, ⟨69, false, (63789/100000)⟩, ⟨69, true, (359037/1000000)⟩, ⟨18, true, (335011/1000000)⟩, ⟨56, true, (172763/500000)⟩, ⟨45, true, (406229/1000000)⟩, ⟨479, true, (21589/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 49, [22, 24], ⟨38, true, (124733/1000000)⟩⟩, ⟨.polynomial 27, [2], ⟨134, false, (16373/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [52, 63, 72, 22, 68, 16, 58], ⟨167, true, (101147/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 11, 32, 71, 72, 61, 58], ⟨478, true, (1938/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [52, 36, 32, 72, 69, 58, 4], ⟨179, true, (127317/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [52, 57, 69, 22, 11, 6, 63], ⟨456, true, (8141/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 57, 24, 35, 12, 0, 63], ⟨457, true, (18949/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 58, 25, 36, 74, 23, 46], ⟨578, true, (202253/1000000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (202253/1000000)⟩, ⟨457, true, (18949/125000)⟩, ⟨456, true, (8141/50000)⟩, ⟨179, true, (127317/1000000)⟩, ⟨478, true, (1938/15625)⟩, ⟨167, true, (101147/1000000)⟩, ⟨134, false, (16373/25000)⟩, ⟨38, true, (124733/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [32, 34, 72, 37, 75, 0], ⟨568, true, (38817/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [33, 35, 73, 38, 72, 21], ⟨689, true, (145683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [56, 0, 13, 74, 58, 50], ⟨56, false, (626341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [38, 41, 71, 72, 73, 25], ⟨136, true, (103861/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [56, 64, 71, 0, 35, 68, 8], ⟨467, true, (127357/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 23, 69, 6, 83, 18, 30], ⟨67, true, (148553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [57, 24, 70, 7, 83, 81, 18], ⟨78, true, (72161/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [58, 25, 71, 8, 60, 13], ⟨347, false, (527209/1000000)⟩⟩]
def state31 : List Endpoint := [⟨347, false, (527209/1000000)⟩, ⟨78, true, (72161/200000)⟩, ⟨67, true, (148553/1000000)⟩, ⟨467, true, (127357/1000000)⟩, ⟨136, true, (103861/1000000)⟩, ⟨56, false, (626341/1000000)⟩, ⟨689, true, (145683/1000000)⟩, ⟨568, true, (38817/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨347, false, (527209/1000000)⟩, ⟨78, true, (72161/200000)⟩, ⟨67, true, (148553/1000000)⟩, ⟨467, true, (127357/1000000)⟩, ⟨56, false, (626341/1000000)⟩, ⟨568, true, (38817/250000)⟩, ⟨578, true, (202253/1000000)⟩, ⟨457, true, (18949/125000)⟩, ⟨179, true, (127317/1000000)⟩, ⟨478, true, (1938/15625)⟩, ⟨167, true, (101147/1000000)⟩, ⟨38, true, (124733/1000000)⟩, ⟨18, true, (335011/1000000)⟩, ⟨479, true, (21589/200000)⟩, ⟨567, true, (52293/500000)⟩, ⟨178, true, (73451/500000)⟩, ⟨157, true, (50487/500000)⟩, ⟨47, true, (162123/1000000)⟩, ⟨789, true, (5693/40000)⟩, ⟨79, true, (118097/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 15, 20, 23, 24, 25, 26, 27, 28, 34, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 16, 37, 7, 36, 5, 33], ⟨678, true, (5153/50000)⟩⟩, ⟨.polynomial 28, [18, 50, 8], ⟨45, true, (81343/200000)⟩⟩, ⟨.polynomial 50, [51, 4, 16], ⟨56, true, (346139/1000000)⟩⟩, ⟨.polynomial 29, [32, 52, 9], ⟨78, false, (290621/500000)⟩⟩, ⟨.polynomial 31, [6, 23, 36], ⟨69, true, (7193/20000)⟩⟩, ⟨.polynomial 1, [32, 50, 0], ⟨689, false, (84769/200000)⟩⟩, ⟨.polynomial 32, [48, 47, 9], ⟨347, true, (313357/1000000)⟩⟩, ⟨.polynomial 48, [48, 47, 6], ⟨378, true, (14453/50000)⟩⟩]
def state32 : List Endpoint := [⟨378, true, (14453/50000)⟩, ⟨347, true, (313357/1000000)⟩, ⟨689, false, (84769/200000)⟩, ⟨69, true, (7193/20000)⟩, ⟨78, false, (290621/500000)⟩, ⟨56, true, (346139/1000000)⟩, ⟨45, true, (81343/200000)⟩, ⟨678, true, (5153/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [18, 16, 40], ⟨169, true, (40183/125000)⟩⟩, ⟨.polynomial 34, [24, 17, 27], ⟨189, true, (13017/31250)⟩⟩, ⟨.polynomial 51, [62, 55, 21, 7, 39], ⟨36, true, (94291/1000000)⟩⟩, ⟨.polynomial 2, [59, 57, 32, 23, 38], ⟨15, true, (57479/500000)⟩⟩, ⟨.polynomial 3, [61, 56, 33, 13, 41], ⟨79, true, (118139/1000000)⟩⟩, ⟨.polynomial 36, [58, 4, 8, 46, 7], ⟨16, true, (149449/1000000)⟩⟩, ⟨.polynomial 37, [62, 13, 59, 20, 10], ⟨568, true, (77707/500000)⟩⟩, ⟨.polynomial 38, [60, 33, 59, 14, 11], ⟨689, true, (5833/40000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (5833/40000)⟩, ⟨568, true, (77707/500000)⟩, ⟨16, true, (149449/1000000)⟩, ⟨79, true, (118139/1000000)⟩, ⟨15, true, (57479/500000)⟩, ⟨36, true, (94291/1000000)⟩, ⟨189, true, (13017/31250)⟩, ⟨169, true, (40183/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 11, [59, 65, 53, 68, 9, 4, 46], ⟨137, true, (33323/200000)⟩⟩, ⟨.polynomial 12, [16, 38, 1, 66, 49, 65, 21], ⟨789, true, (142487/1000000)⟩⟩, ⟨.polynomial 13, [30, 31, 62, 55, 64, 27, 41], ⟨47, true, (81333/500000)⟩⟩, ⟨.polynomial 42, [31, 53, 9, 68, 65, 25, 46], ⟨157, true, (101203/1000000)⟩⟩, ⟨.polynomial 14, [59, 67, 68, 57, 70, 0, 50], ⟨178, true, (29399/200000)⟩⟩, ⟨.polynomial 16, [69, 53, 41, 23, 42, 20, 48], ⟨567, true, (104671/1000000)⟩⟩, ⟨.polynomial 43, [20, 4, 61, 9, 72, 56, 51], ⟨479, true, (21651/200000)⟩⟩, ⟨.polynomial 18, [4, 72, 30], ⟨45, true, (203629/500000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (203629/500000)⟩, ⟨479, true, (21651/200000)⟩, ⟨567, true, (104671/1000000)⟩, ⟨178, true, (29399/200000)⟩, ⟨157, true, (101203/1000000)⟩, ⟨47, true, (81333/500000)⟩, ⟨789, true, (142487/1000000)⟩, ⟨137, true, (33323/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 20, [73, 26, 2], ⟨56, true, (21639/62500)⟩⟩, ⟨.polynomial 21, [11, 70, 58], ⟨18, true, (335449/1000000)⟩⟩, ⟨.polynomial 23, [28, 13, 58], ⟨69, true, (89923/250000)⟩⟩, ⟨.polynomial 45, [72, 54, 11], ⟨69, false, (63767/100000)⟩⟩, ⟨.polynomial 46, [35, 65, 8], ⟨145, true, (69159/200000)⟩⟩, ⟨.polynomial 25, [8, 37, 11], ⟨189, true, (416799/1000000)⟩⟩, ⟨.polynomial 49, [22, 26], ⟨38, true, (124823/1000000)⟩⟩, ⟨.polynomial 27, [2], ⟨134, false, (130841/200000)⟩⟩]
def state35 : List Endpoint := [⟨134, false, (130841/200000)⟩, ⟨38, true, (124823/1000000)⟩, ⟨189, true, (416799/1000000)⟩, ⟨145, true, (69159/200000)⟩, ⟨69, false, (63767/100000)⟩, ⟨69, true, (89923/250000)⟩, ⟨18, true, (335449/1000000)⟩, ⟨56, true, (21639/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [63, 74, 83, 21, 79, 15, 69], ⟨167, true, (25289/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 11, 35, 82, 83, 72, 69], ⟨478, true, (124083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 40, 35, 83, 80, 69, 4], ⟨179, true, (31839/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [63, 68, 80, 21, 11, 6, 74], ⟨456, true, (32607/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 68, 23, 38, 12, 0, 74], ⟨457, true, (151807/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 69, 24, 39, 85, 22, 57], ⟨578, true, (101161/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [34, 37, 83, 40, 86, 0], ⟨568, true, (6217/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [35, 38, 84, 41, 83, 21], ⟨689, true, (145851/1000000)⟩⟩]
def state36 : List Endpoint := [⟨689, true, (145851/1000000)⟩, ⟨568, true, (6217/40000)⟩, ⟨578, true, (101161/500000)⟩, ⟨457, true, (151807/1000000)⟩, ⟨456, true, (32607/200000)⟩, ⟨179, true, (31839/250000)⟩, ⟨478, true, (124083/1000000)⟩, ⟨167, true, (25289/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨689, true, (145851/1000000)⟩, ⟨568, true, (6217/40000)⟩, ⟨578, true, (101161/500000)⟩, ⟨457, true, (151807/1000000)⟩, ⟨179, true, (31839/250000)⟩, ⟨478, true, (124083/1000000)⟩, ⟨167, true, (25289/250000)⟩, ⟨134, false, (130841/200000)⟩, ⟨38, true, (124823/1000000)⟩, ⟨69, true, (89923/250000)⟩, ⟨18, true, (335449/1000000)⟩, ⟨56, true, (21639/62500)⟩, ⟨479, true, (21651/200000)⟩, ⟨567, true, (104671/1000000)⟩, ⟨178, true, (29399/200000)⟩, ⟨157, true, (101203/1000000)⟩, ⟨47, true, (81333/500000)⟩, ⟨789, true, (142487/1000000)⟩, ⟨137, true, (33323/200000)⟩, ⟨16, true, (149449/1000000)⟩, ⟨79, true, (118139/1000000)⟩, ⟨347, true, (313357/1000000)⟩, ⟨347, false, (527209/1000000)⟩, ⟨467, true, (127357/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 33, 40, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [31, 0, 9, 49, 33, 25], ⟨56, false, (626173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 24, 46, 47, 48, 19], ⟨136, true, (52129/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [31, 39, 46, 0, 23, 43, 7], ⟨467, true, (31849/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [31, 18, 44, 6, 58, 14, 22], ⟨67, true, (74401/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [32, 19, 45, 7, 58, 56, 14], ⟨78, true, (180471/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 20, 46, 8, 35, 12], ⟨347, false, (21059/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 21, 47, 9, 46, 7, 43], ⟨678, true, (51543/500000)⟩⟩, ⟨.polynomial 28, [23, 60, 10], ⟨45, true, (407473/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (407473/1000000)⟩, ⟨678, true, (51543/500000)⟩, ⟨347, false, (21059/40000)⟩, ⟨78, true, (180471/500000)⟩, ⟨67, true, (74401/500000)⟩, ⟨467, true, (31849/250000)⟩, ⟨136, true, (52129/500000)⟩, ⟨56, false, (626173/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [61, 4, 21], ⟨56, true, (346473/1000000)⟩⟩, ⟨.polynomial 29, [42, 62, 11], ⟨78, false, (581173/1000000)⟩⟩, ⟨.polynomial 31, [6, 30, 46], ⟨69, true, (359941/1000000)⟩⟩, ⟨.polynomial 1, [42, 60, 0], ⟨689, false, (211777/500000)⟩⟩, ⟨.polynomial 32, [58, 57, 9], ⟨347, true, (78349/250000)⟩⟩, ⟨.polynomial 48, [58, 57, 6], ⟨378, true, (144543/500000)⟩⟩, ⟨.polynomial 33, [20, 18, 50], ⟨169, true, (40189/125000)⟩⟩, ⟨.polynomial 34, [29, 19, 32], ⟨189, true, (208419/500000)⟩⟩]
def state38 : List Endpoint := [⟨189, true, (208419/500000)⟩, ⟨169, true, (40189/125000)⟩, ⟨378, true, (144543/500000)⟩, ⟨347, true, (78349/250000)⟩, ⟨689, false, (211777/500000)⟩, ⟨69, true, (359941/1000000)⟩, ⟨78, false, (581173/1000000)⟩, ⟨56, true, (346473/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 51, [72, 65, 24, 7, 49], ⟨36, true, (47187/500000)⟩⟩, ⟨.polynomial 2, [69, 67, 42, 27, 48], ⟨15, true, (28753/250000)⟩⟩, ⟨.polynomial 3, [71, 66, 43, 13, 51], ⟨79, true, (29539/250000)⟩⟩, ⟨.polynomial 36, [68, 4, 8, 56, 7], ⟨16, true, (149627/1000000)⟩⟩, ⟨.polynomial 37, [72, 13, 69, 22, 10], ⟨568, true, (77737/500000)⟩⟩, ⟨.polynomial 38, [70, 38, 69, 14, 11], ⟨689, true, (145899/1000000)⟩⟩, ⟨.polynomial 11, [69, 75, 63, 78, 9, 4, 56], ⟨137, true, (83323/500000)⟩⟩, ⟨.polynomial 12, [16, 48, 1, 76, 59, 75, 22], ⟨789, true, (7127/50000)⟩⟩]
def state39 : List Endpoint := [⟨789, true, (7127/50000)⟩, ⟨137, true, (83323/500000)⟩, ⟨689, true, (145899/1000000)⟩, ⟨568, true, (77737/500000)⟩, ⟨16, true, (149627/1000000)⟩, ⟨79, true, (29539/250000)⟩, ⟨15, true, (28753/250000)⟩, ⟨36, true, (47187/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [34, 36, 72, 65, 74, 29, 51], ⟨47, true, (40723/250000)⟩⟩, ⟨.polynomial 42, [35, 63, 9, 78, 75, 27, 56], ⟨157, true, (12661/125000)⟩⟩, ⟨.polynomial 14, [69, 77, 78, 67, 80, 0, 60], ⟨178, true, (147029/1000000)⟩⟩, ⟨.polynomial 16, [79, 63, 51, 23, 52, 20, 58], ⟨567, true, (20941/200000)⟩⟩, ⟨.polynomial 43, [20, 4, 71, 9, 82, 66, 61], ⟨479, true, (21681/200000)⟩⟩, ⟨.polynomial 18, [4, 82, 32], ⟨45, true, (407699/1000000)⟩⟩, ⟨.polynomial 20, [83, 26, 2], ⟨56, true, (346507/1000000)⟩⟩, ⟨.polynomial 21, [11, 80, 68], ⟨18, true, (335627/1000000)⟩⟩]
def state40 : List Endpoint := [⟨18, true, (335627/1000000)⟩, ⟨56, true, (346507/1000000)⟩, ⟨45, true, (407699/1000000)⟩, ⟨479, true, (21681/200000)⟩, ⟨567, true, (20941/200000)⟩, ⟨178, true, (147029/1000000)⟩, ⟨157, true, (12661/125000)⟩, ⟨47, true, (40723/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 23, [28, 13, 68], ⟨69, true, (179979/500000)⟩⟩, ⟨.polynomial 45, [82, 64, 11], ⟨69, false, (159399/250000)⟩⟩, ⟨.polynomial 46, [37, 75, 8], ⟨145, true, (69219/200000)⟩⟩, ⟨.polynomial 25, [8, 39, 11], ⟨189, true, (16677/40000)⟩⟩, ⟨.polynomial 49, [22, 26], ⟨38, true, (62427/500000)⟩⟩, ⟨.polynomial 27, [2], ⟨134, false, (130781/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [73, 84, 93, 21, 89, 15, 79], ⟨167, true, (2529/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [38, 11, 35, 92, 93, 82, 79], ⟨478, true, (124101/1000000)⟩⟩]
def state41 : List Endpoint := [⟨478, true, (124101/1000000)⟩, ⟨167, true, (2529/25000)⟩, ⟨134, false, (130781/200000)⟩, ⟨38, true, (62427/500000)⟩, ⟨189, true, (16677/40000)⟩, ⟨145, true, (69219/200000)⟩, ⟨69, false, (159399/250000)⟩, ⟨69, true, (179979/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨478, true, (124101/1000000)⟩, ⟨167, true, (2529/25000)⟩, ⟨134, false, (130781/200000)⟩, ⟨38, true, (62427/500000)⟩, ⟨189, true, (16677/40000)⟩, ⟨145, true, (69219/200000)⟩, ⟨69, false, (159399/250000)⟩, ⟨69, true, (179979/500000)⟩, ⟨18, true, (335627/1000000)⟩, ⟨56, true, (346507/1000000)⟩, ⟨45, true, (407699/1000000)⟩, ⟨479, true, (21681/200000)⟩, ⟨567, true, (20941/200000)⟩, ⟨178, true, (147029/1000000)⟩, ⟨157, true, (12661/125000)⟩, ⟨47, true, (40723/250000)⟩, ⟨789, true, (7127/50000)⟩, ⟨137, true, (83323/500000)⟩, ⟨568, true, (77737/500000)⟩, ⟨16, true, (149627/1000000)⟩, ⟨79, true, (29539/250000)⟩, ⟨347, true, (78349/250000)⟩, ⟨78, false, (581173/1000000)⟩, ⟨678, true, (51543/500000)⟩, ⟨347, false, (21059/40000)⟩, ⟨78, true, (180471/500000)⟩, ⟨67, true, (74401/500000)⟩, ⟨467, true, (31849/250000)⟩, ⟨578, true, (101161/500000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 27, 30, 33, 34, 35, 36, 37, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [38, 28, 25, 58, 55, 44, 4], ⟨179, true, (127369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [38, 43, 55, 20, 11, 6, 49], ⟨456, true, (163127/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 43, 22, 28, 12, 0, 49], ⟨457, true, (151897/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 44, 23, 29, 60, 21, 32], ⟨578, true, (40469/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [26, 27, 58, 30, 61, 0], ⟨568, true, (77739/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [27, 28, 59, 31, 58, 21], ⟨689, true, (36477/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [42, 0, 13, 60, 44, 36], ⟨56, false, (156529/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [31, 34, 57, 58, 59, 24], ⟨136, true, (104409/1000000)⟩⟩]
def state42 : List Endpoint := [⟨136, true, (104409/1000000)⟩, ⟨56, false, (156529/250000)⟩, ⟨689, true, (36477/250000)⟩, ⟨568, true, (77739/500000)⟩, ⟨578, true, (40469/200000)⟩, ⟨457, true, (151897/1000000)⟩, ⟨456, true, (163127/1000000)⟩, ⟨179, true, (127369/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [42, 50, 57, 0, 29, 54, 8], ⟨467, true, (127411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 23, 55, 6, 69, 18, 28], ⟨67, true, (18613/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 24, 56, 7, 69, 67, 18], ⟨78, true, (360997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [44, 25, 57, 8, 46, 13], ⟨347, false, (526179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 26, 58, 9, 57, 7, 54], ⟨678, true, (51547/500000)⟩⟩, ⟨.polynomial 28, [28, 71, 10], ⟨45, true, (407789/1000000)⟩⟩, ⟨.polynomial 50, [72, 4, 26], ⟨56, true, (346609/1000000)⟩⟩, ⟨.polynomial 29, [53, 73, 11], ⟨78, false, (11623/20000)⟩⟩]
def state43 : List Endpoint := [⟨78, false, (11623/20000)⟩, ⟨56, true, (346609/1000000)⟩, ⟨45, true, (407789/1000000)⟩, ⟨678, true, (51547/500000)⟩, ⟨347, false, (526179/1000000)⟩, ⟨78, true, (360997/1000000)⟩, ⟨67, true, (18613/125000)⟩, ⟨467, true, (127411/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [6, 36, 57], ⟨69, true, (18003/50000)⟩⟩, ⟨.polynomial 1, [53, 71, 0], ⟨689, false, (84687/200000)⟩⟩, ⟨.polynomial 32, [69, 68, 9], ⟨347, true, (313411/1000000)⟩⟩, ⟨.polynomial 48, [69, 68, 6], ⟨378, true, (144547/500000)⟩⟩, ⟨.polynomial 33, [21, 19, 61], ⟨169, true, (321529/1000000)⟩⟩, ⟨.polynomial 34, [34, 20, 37], ⟨189, true, (208469/500000)⟩⟩, ⟨.polynomial 51, [83, 76, 25, 7, 60], ⟨36, true, (47203/500000)⟩⟩, ⟨.polynomial 2, [80, 78, 53, 31, 59], ⟨15, true, (57517/500000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (57517/500000)⟩, ⟨36, true, (47203/500000)⟩, ⟨189, true, (208469/500000)⟩, ⟨169, true, (321529/1000000)⟩, ⟨378, true, (144547/500000)⟩, ⟨347, true, (313411/1000000)⟩, ⟨689, false, (84687/200000)⟩, ⟨69, true, (18003/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [82, 77, 54, 13, 62], ⟨79, true, (118163/1000000)⟩⟩, ⟨.polynomial 36, [79, 4, 8, 67, 7], ⟨16, true, (74849/500000)⟩⟩, ⟨.polynomial 37, [83, 13, 80, 22, 10], ⟨568, true, (155493/1000000)⟩⟩, ⟨.polynomial 38, [81, 43, 80, 14, 11], ⟨689, true, (145923/1000000)⟩⟩, ⟨.polynomial 11, [80, 86, 74, 89, 9, 4, 67], ⟨137, true, (83329/500000)⟩⟩, ⟨.polynomial 12, [16, 59, 1, 87, 70, 86, 22], ⟨789, true, (71279/500000)⟩⟩, ⟨.polynomial 13, [38, 41, 83, 76, 85, 30, 62], ⟨47, true, (32599/200000)⟩⟩, ⟨.polynomial 42, [39, 74, 9, 89, 86, 27, 67], ⟨157, true, (2533/25000)⟩⟩]
def state45 : List Endpoint := [⟨157, true, (2533/25000)⟩, ⟨47, true, (32599/200000)⟩, ⟨789, true, (71279/500000)⟩, ⟨137, true, (83329/500000)⟩, ⟨689, true, (145923/1000000)⟩, ⟨568, true, (155493/1000000)⟩, ⟨16, true, (74849/500000)⟩, ⟨79, true, (118163/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨157, true, (2533/25000)⟩, ⟨47, true, (32599/200000)⟩, ⟨789, true, (71279/500000)⟩, ⟨137, true, (83329/500000)⟩, ⟨689, true, (145923/1000000)⟩, ⟨568, true, (155493/1000000)⟩, ⟨16, true, (74849/500000)⟩, ⟨79, true, (118163/1000000)⟩, ⟨36, true, (47203/500000)⟩, ⟨378, true, (144547/500000)⟩, ⟨347, true, (313411/1000000)⟩, ⟨78, false, (11623/20000)⟩, ⟨45, true, (407789/1000000)⟩, ⟨678, true, (51547/500000)⟩, ⟨347, false, (526179/1000000)⟩, ⟨78, true, (360997/1000000)⟩, ⟨67, true, (18613/125000)⟩, ⟨467, true, (127411/1000000)⟩, ⟨56, false, (156529/250000)⟩, ⟨578, true, (40469/200000)⟩, ⟨457, true, (151897/1000000)⟩, ⟨179, true, (127369/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 16, 18, 19, 20, 21, 22, 23, 25, 28, 29, 31, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 14, [41, 49, 50, 39, 52, 0, 32], ⟨178, true, (73521/500000)⟩⟩, ⟨.polynomial 16, [51, 35, 23, 17, 24, 14, 30], ⟨567, true, (52359/500000)⟩⟩, ⟨.polynomial 43, [14, 4, 43, 9, 54, 38, 33], ⟨479, true, (21693/200000)⟩⟩, ⟨.polynomial 18, [4, 54, 23], ⟨45, true, (101973/250000)⟩⟩, ⟨.polynomial 20, [55, 20, 2], ⟨56, true, (173311/500000)⟩⟩, ⟨.polynomial 21, [11, 52, 40], ⟨18, true, (167849/500000)⟩⟩, ⟨.polynomial 23, [22, 13, 40], ⟨69, true, (360067/1000000)⟩⟩, ⟨.polynomial 45, [54, 36, 11], ⟨69, false, (159393/250000)⟩⟩]
def state46 : List Endpoint := [⟨69, false, (159393/250000)⟩, ⟨69, true, (360067/1000000)⟩, ⟨18, true, (167849/500000)⟩, ⟨56, true, (173311/500000)⟩, ⟨45, true, (101973/250000)⟩, ⟨479, true, (21693/200000)⟩, ⟨567, true, (52359/500000)⟩, ⟨178, true, (73521/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 46, [28, 47, 8], ⟨145, true, (346217/1000000)⟩⟩, ⟨.polynomial 25, [8, 30, 11], ⟨189, true, (416969/1000000)⟩⟩, ⟨.polynomial 49, [19, 21], ⟨38, true, (1951/15625)⟩⟩, ⟨.polynomial 27, [2], ⟨134, false, (653783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [45, 56, 65, 20, 61, 15, 51], ⟨167, true, (101161/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 11, 29, 64, 65, 54, 51], ⟨478, true, (31027/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [45, 33, 29, 65, 62, 51, 4], ⟨179, true, (63687/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [45, 50, 62, 21, 11, 6, 56], ⟨456, true, (32633/200000)⟩⟩]
def state47 : List Endpoint := [⟨456, true, (32633/200000)⟩, ⟨179, true, (63687/500000)⟩, ⟨478, true, (31027/250000)⟩, ⟨167, true, (101161/1000000)⟩, ⟨134, false, (653783/1000000)⟩, ⟨38, true, (1951/15625)⟩, ⟨189, true, (416969/1000000)⟩, ⟨145, true, (346217/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 50, 23, 32, 12, 0, 56], ⟨457, true, (30387/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 51, 24, 33, 67, 22, 39], ⟨578, true, (12647/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [29, 31, 65, 34, 68, 0], ⟨568, true, (31099/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [30, 32, 66, 35, 65, 21], ⟨689, true, (72963/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [49, 0, 13, 67, 51, 43], ⟨56, false, (313049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [35, 38, 64, 65, 66, 24], ⟨136, true, (10447/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [49, 57, 64, 0, 32, 61, 8], ⟨467, true, (127417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 23, 62, 6, 76, 18, 29], ⟨67, true, (29789/200000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (29789/200000)⟩, ⟨467, true, (127417/1000000)⟩, ⟨136, true, (10447/100000)⟩, ⟨56, false, (313049/500000)⟩, ⟨689, true, (72963/500000)⟩, ⟨568, true, (31099/200000)⟩, ⟨578, true, (12647/62500)⟩, ⟨457, true, (30387/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 24, 63, 7, 76, 74, 18], ⟨78, true, (18051/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [51, 25, 64, 8, 53, 13], ⟨347, false, (263031/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [52, 26, 65, 9, 64, 7, 61], ⟨678, true, (103097/1000000)⟩⟩, ⟨.polynomial 28, [28, 78, 10], ⟨45, true, (40793/100000)⟩⟩, ⟨.polynomial 50, [79, 4, 26], ⟨56, true, (346663/1000000)⟩⟩, ⟨.polynomial 29, [60, 80, 11], ⟨78, false, (581143/1000000)⟩⟩, ⟨.polynomial 31, [6, 37, 64], ⟨69, true, (90027/250000)⟩⟩, ⟨.polynomial 1, [60, 78, 0], ⟨689, false, (423387/1000000)⟩⟩]
def state49 : List Endpoint := [⟨689, false, (423387/1000000)⟩, ⟨69, true, (90027/250000)⟩, ⟨78, false, (581143/1000000)⟩, ⟨56, true, (346663/1000000)⟩, ⟨45, true, (40793/100000)⟩, ⟨678, true, (103097/1000000)⟩, ⟨347, false, (263031/500000)⟩, ⟨78, true, (18051/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨689, false, (423387/1000000)⟩, ⟨69, true, (90027/250000)⟩, ⟨78, false, (581143/1000000)⟩, ⟨56, true, (346663/1000000)⟩, ⟨45, true, (40793/100000)⟩, ⟨678, true, (103097/1000000)⟩, ⟨347, false, (263031/500000)⟩, ⟨78, true, (18051/50000)⟩, ⟨67, true, (29789/200000)⟩, ⟨467, true, (127417/1000000)⟩, ⟨56, false, (313049/500000)⟩, ⟨578, true, (12647/62500)⟩, ⟨457, true, (30387/200000)⟩, ⟨179, true, (63687/500000)⟩, ⟨478, true, (31027/250000)⟩, ⟨167, true, (101161/1000000)⟩, ⟨38, true, (1951/15625)⟩, ⟨18, true, (167849/500000)⟩, ⟨479, true, (21693/200000)⟩, ⟨178, true, (73521/500000)⟩, ⟨789, true, (71279/500000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 18, 19, 21, 26, 29, 31, 34, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 32, [42, 41, 9], ⟨347, true, (313417/1000000)⟩⟩, ⟨.polynomial 33, [16, 14, 33], ⟨169, true, (64307/200000)⟩⟩, ⟨.polynomial 34, [21, 15, 22], ⟨189, true, (208487/500000)⟩⟩, ⟨.polynomial 51, [55, 48, 19, 6, 32], ⟨36, true, (94417/1000000)⟩⟩, ⟨.polynomial 2, [52, 50, 26, 21, 31], ⟨15, true, (57521/500000)⟩⟩, ⟨.polynomial 3, [54, 49, 27, 12, 34], ⟨79, true, (59083/500000)⟩⟩, ⟨.polynomial 36, [51, 4, 7, 39, 6], ⟨16, true, (149727/1000000)⟩⟩, ⟨.polynomial 37, [55, 12, 52, 18, 9], ⟨568, true, (311/2000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (311/2000)⟩, ⟨16, true, (149727/1000000)⟩, ⟨79, true, (59083/500000)⟩, ⟨15, true, (57521/500000)⟩, ⟨36, true, (94417/1000000)⟩, ⟨189, true, (208487/500000)⟩, ⟨169, true, (64307/200000)⟩, ⟨347, true, (313417/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 38, [53, 28, 52, 13, 10], ⟨689, true, (145931/1000000)⟩⟩, ⟨.polynomial 11, [52, 58, 46, 61, 8, 4, 39], ⟨137, true, (166663/1000000)⟩⟩, ⟨.polynomial 12, [15, 32, 1, 59, 42, 58, 20], ⟨789, true, (35641/250000)⟩⟩, ⟨.polynomial 13, [28, 29, 55, 48, 57, 25, 35], ⟨47, true, (40759/250000)⟩⟩, ⟨.polynomial 42, [29, 46, 9, 61, 58, 23, 39], ⟨157, true, (25333/250000)⟩⟩, ⟨.polynomial 14, [52, 60, 61, 50, 63, 0, 43], ⟨178, true, (147047/1000000)⟩⟩, ⟨.polynomial 16, [62, 46, 35, 22, 36, 19, 41], ⟨567, true, (26181/250000)⟩⟩, ⟨.polynomial 43, [19, 4, 54, 9, 65, 49, 44], ⟨479, true, (108491/1000000)⟩⟩]
def state51 : List Endpoint := [⟨479, true, (108491/1000000)⟩, ⟨567, true, (26181/250000)⟩, ⟨178, true, (147047/1000000)⟩, ⟨157, true, (25333/250000)⟩, ⟨47, true, (40759/250000)⟩, ⟨789, true, (35641/250000)⟩, ⟨137, true, (166663/1000000)⟩, ⟨689, true, (145931/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 18, [4, 65, 28], ⟨45, true, (407971/1000000)⟩⟩, ⟨.polynomial 19, [5, 11, 1], ⟨49, true, (389693/1000000)⟩⟩, ⟨.polynomial 20, [67, 26, 3], ⟨56, true, (346669/1000000)⟩⟩, ⟨.polynomial 21, [12, 64, 52], ⟨18, true, (335727/1000000)⟩⟩, ⟨.polynomial 45, [65, 47, 11], ⟨69, false, (159391/250000)⟩⟩, ⟨.polynomial 46, [33, 58, 8], ⟨145, true, (346267/1000000)⟩⟩, ⟨.polynomial 25, [8, 35, 11], ⟨189, true, (83397/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 65, 74, 19, 70, 13, 60], ⟨167, true, (50581/500000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (50581/500000)⟩, ⟨189, true, (83397/200000)⟩, ⟨145, true, (346267/1000000)⟩, ⟨69, false, (159391/250000)⟩, ⟨18, true, (335727/1000000)⟩, ⟨56, true, (346669/1000000)⟩, ⟨49, true, (389693/1000000)⟩, ⟨45, true, (407971/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 9, 32, 73, 74, 63, 60], ⟨478, true, (124111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [54, 36, 32, 74, 71, 60, 2], ⟨179, true, (7961/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [54, 59, 71, 19, 9, 4, 65], ⟨456, true, (163181/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 59, 21, 35, 10, 0, 65], ⟨457, true, (151951/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 60, 22, 36, 76, 20, 49], ⟨578, true, (40471/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [31, 34, 74, 37, 77, 0], ⟨568, true, (155501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [36, 39, 71, 72, 73, 20], ⟨136, true, (52247/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [57, 64, 71, 0, 30, 68, 6], ⟨467, true, (127419/1000000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (127419/1000000)⟩, ⟨136, true, (52247/500000)⟩, ⟨568, true, (155501/1000000)⟩, ⟨578, true, (40471/200000)⟩, ⟨457, true, (151951/1000000)⟩, ⟨456, true, (163181/1000000)⟩, ⟨179, true, (7961/62500)⟩, ⟨478, true, (124111/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨467, true, (127419/1000000)⟩, ⟨568, true, (155501/1000000)⟩, ⟨578, true, (40471/200000)⟩, ⟨457, true, (151951/1000000)⟩, ⟨179, true, (7961/62500)⟩, ⟨167, true, (50581/500000)⟩, ⟨18, true, (335727/1000000)⟩, ⟨56, true, (346669/1000000)⟩, ⟨49, true, (389693/1000000)⟩, ⟨178, true, (147047/1000000)⟩, ⟨157, true, (25333/250000)⟩, ⟨789, true, (35641/250000)⟩, ⟨16, true, (149727/1000000)⟩, ⟨79, true, (59083/500000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 2, 3, 4, 6, 8, 12, 13, 14, 18, 19, 21, 25, 26, 53, 54, 55, 57, 59, 61, 64, 65, 66, 68, 69, 73, 74, 76, 77, 78, 80, 81, 82, 83] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [17, 10, 24, 3, 33, 7, 12], ⟨67, true, (74481/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 11, 25, 4, 33, 31, 7], ⟨78, true, (361029/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [19, 12, 26, 5, 25, 3, 23], ⟨678, true, (51549/500000)⟩⟩, ⟨.polynomial 29, [22, 34, 5], ⟨78, false, (29057/50000)⟩⟩, ⟨.polynomial 31, [3, 17, 24], ⟨69, true, (5627/15625)⟩⟩, ⟨.polynomial 1, [23, 33, 0], ⟨689, false, (423367/1000000)⟩⟩, ⟨.polynomial 32, [32, 31, 6], ⟨347, true, (313419/1000000)⟩⟩, ⟨.polynomial 33, [12, 11, 27], ⟨169, true, (160769/500000)⟩⟩]
def state54 : List Endpoint := [⟨169, true, (160769/500000)⟩, ⟨347, true, (313419/1000000)⟩, ⟨689, false, (423367/1000000)⟩, ⟨69, true, (5627/15625)⟩, ⟨78, false, (29057/50000)⟩, ⟨678, true, (51549/500000)⟩, ⟨78, true, (361029/1000000)⟩, ⟨67, true, (74481/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 34, [17, 12, 19], ⟨189, true, (416987/1000000)⟩⟩, ⟨.polynomial 3, [40, 36, 24, 7, 28], ⟨79, true, (118167/1000000)⟩⟩, ⟨.polynomial 36, [38, 2, 5, 31, 4], ⟨16, true, (149739/1000000)⟩⟩, ⟨.polynomial 37, [41, 8, 39, 13, 7], ⟨568, true, (155503/1000000)⟩⟩, ⟨.polynomial 38, [40, 23, 39, 9, 8], ⟨689, true, (72967/500000)⟩⟩, ⟨.polynomial 42, [19, 35, 4, 44, 42, 15, 31], ⟨157, true, (101337/1000000)⟩⟩, ⟨.polynomial 52, [46, 6, 30, 3, 22, 35, 32], ⟨146, true, (162157/1000000)⟩⟩, ⟨.polynomial 16, [45, 35, 29, 14, 30, 12, 33], ⟨567, true, (52363/500000)⟩⟩]
def state55 : List Endpoint := [⟨567, true, (52363/500000)⟩, ⟨146, true, (162157/1000000)⟩, ⟨157, true, (101337/1000000)⟩, ⟨689, true, (72967/500000)⟩, ⟨568, true, (155503/1000000)⟩, ⟨16, true, (149739/1000000)⟩, ⟨79, true, (118167/1000000)⟩, ⟨189, true, (416987/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 21, [5, 44, 37], ⟨18, true, (335739/1000000)⟩⟩, ⟨.polynomial 23, [16, 7, 37], ⟨69, true, (360129/1000000)⟩⟩, ⟨.polynomial 45, [46, 36, 5], ⟨69, false, (637561/1000000)⟩⟩, ⟨.polynomial 53, [5, 3, 24], ⟨156, true, (12289/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [1, 40, 10, 19, 50, 8, 34], ⟨578, true, (50589/250000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (50589/250000)⟩, ⟨156, true, (12289/40000)⟩, ⟨69, false, (637561/1000000)⟩, ⟨69, true, (360129/1000000)⟩, ⟨18, true, (335739/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-335739/1000000),[])]
def factor3 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-149739/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-12289/40000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-313419/1000000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-162157/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-360129/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-118167/1000000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-50589/250000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (335739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((335739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (149739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((149739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (12289/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((12289/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (313419/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((313419/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (162157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((162157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (360129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((360129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (118167/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((118167/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (50589/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((50589/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(135189/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((114811/250000),(220/251)), ((88123/250000),(220/251)), ((49081/250000),(669639/1000000)), ((191731/1000000),(712217/1000000)), ((6593/12500),(220/251)), ((79179/100000),1), ((31/251),(553493/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(135189/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((114811/250000),(220/251)), ((198859/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((79179/100000),1), ((31/251),(553493/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(10962/15625)⟩, ⟨0,11,false,(553493/1000000)⟩, ⟨1,0,false,(553493/1000000)⟩, ⟨1,10,true,(79179/100000)⟩, ⟨1,13,true,(163501/200000)⟩, ⟨2,0,false,(135189/250000)⟩, ⟨2,5,true,(114811/250000)⟩, ⟨3,6,true,(198859/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(135189/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((114811/250000),(220/251)), ((88123/250000),(220/251)), ((49081/250000),(357169/500000)), ((95469/500000),(874623/1000000)), ((65223/125000),(220/251)), ((79179/100000),1), ((31/251),(553493/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨4,7,false,(426061/500000)⟩, ⟨5,8,false,(874623/1000000)⟩, ⟨6,7,false,(357169/500000)⟩, ⟨7,9,true,(65223/125000)⟩, ⟨8,8,true,(166297/1000000)⟩, ⟨9,7,true,(49081/250000)⟩, ⟨10,6,true,(88123/250000)⟩, ⟨11,8,true,(95469/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨12,8,false,(71301/100000)⟩, ⟨13,7,false,(669639/1000000)⟩, ⟨7,9,true,(131853/250000)⟩, ⟨11,8,true,(191731/1000000)⟩, ⟨12,8,false,(712217/1000000)⟩, ⟨7,9,true,(6593/12500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAPR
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_bounds p hs hstate56


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (0,4,6) false, Bracket.fact (5,7,8) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5773520461909/62750000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((9624174377627/138050000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((22387507929/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((169169297/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((284853638533/3451250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((5670071399/172562500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6684705998369/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    have hp : InTriangle (W 7) (W 1) (W 8) (W 9) := ⟨Bracket.read_sound (b := (1,8,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 1) (W 8) (W 9) := by
      intro hq
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (1,8,6) false
    exact h
  let tb18 := (Bracket.fact (1,8,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (84821167547/151250000000)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (17316487/31375000)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨125, true, (903185571423/3451250000000)⟩, ⟨124, true, (66428832453/151250000000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (84821167547/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((84821167547/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (35847859/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35847859/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (17316487/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((17316487/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (13151905609/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((13151905609/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (26902141/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-26902141/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,1) true (903185571423/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-903185571423/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (66428832453/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-66428832453/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(-1,[467, 59]), (-1,[679, 45]), (1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 47, 22], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 0, [10, 55, 48], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [9, 49, 16], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [55, 51, 54, 52, 10], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [57, 48, 55, 49, 13], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [1, 37, 57, 39, 15], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 5, [58, 37, 57, 38, 16], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [49, 31, 48, 37, 9], ⟨127, true, (1141/10000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (1141/10000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, true, (73633/250000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨69, false, (138099/200000)⟩, ⟨568, false, (100899/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 27, 55, 33, 6], ⟨16, true, (102863/1000000)⟩⟩, ⟨.polynomial 8, [64, 2, 53, 41, 18], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [62, 29, 57, 4, 18], ⟨568, true, (122091/1000000)⟩⟩, ⟨.polynomial 10, [58, 28, 55, 30, 19], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [60, 5, 56, 35, 12], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [53, 66, 43, 71, 51, 9, 23], ⟨137, true, (39183/250000)⟩⟩, ⟨.polynomial 13, [30, 1, 2, 67, 29, 66, 13], ⟨789, true, (124181/1000000)⟩⟩, ⟨.polynomial 14, [64, 41, 59, 45, 63, 42, 15], ⟨47, true, (71839/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (71839/500000)⟩, ⟨789, true, (124181/1000000)⟩, ⟨137, true, (39183/250000)⟩, ⟨59, true, (21567/200000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨568, true, (122091/1000000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨16, true, (102863/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [48, 66, 68, 46, 71, 40, 26], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 16, [32, 66, 12, 36, 63, 0, 17], ⟨67, true, (21923/200000)⟩⟩, ⟨.polynomial 17, [70, 33, 11, 0, 5, 34, 25], ⟨567, true, (98343/1000000)⟩⟩, ⟨.polynomial 18, [72, 7, 64, 40, 71, 34, 16], ⟨578, true, (29447/200000)⟩⟩, ⟨.polynomial 19, [4, 73, 53], ⟨45, true, (164839/500000)⟩⟩, ⟨.polynomial 20, [5, 16, 47], ⟨49, true, (339917/1000000)⟩⟩, ⟨.polynomial 21, [75, 4, 3], ⟨56, true, (150479/500000)⟩⟩, ⟨.polynomial 22, [14, 70, 42], ⟨18, true, (288863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (288863/1000000)⟩, ⟨56, true, (150479/500000)⟩, ⟨49, true, (339917/1000000)⟩, ⟨45, true, (164839/500000)⟩, ⟨578, true, (29447/200000)⟩, ⟨567, true, (98343/1000000)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [6, 71, 40], ⟨78, true, (59123/200000)⟩⟩, ⟨.polynomial 24, [7, 20, 40], ⟨69, true, (152927/500000)⟩⟩, ⟨.polynomial 25, [50, 6, 9], ⟨158, true, (383913/1000000)⟩⟩, ⟨.polynomial 26, [10, 45, 12], ⟨189, true, (360859/1000000)⟩⟩, ⟨.polynomial 27, [24], ⟨13, true, (103239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 68, 85, 86, 79, 15, 59], ⟨167, true, (50049/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [40, 63, 83, 14, 43, 36], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [40, 20, 78, 8, 27, 7], ⟨16, true, (110139/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (110139/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨167, true, (50049/500000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨189, true, (360859/1000000)⟩, ⟨158, true, (383913/1000000)⟩, ⟨69, true, (152927/500000)⟩, ⟨78, true, (59123/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [41, 12, 7, 85, 19, 76], ⟨79, true, (55003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [42, 13, 8, 86, 44, 37], ⟨378, false, (63817/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [43, 14, 9, 87, 82, 57, 6], ⟨179, true, (121421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [43, 54, 82, 3, 83, 42], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [44, 55, 83, 4, 15, 70, 68], ⟨456, true, (36301/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [45, 56, 84, 5, 15, 66, 27], ⟨469, true, (2458/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [46, 57, 85, 6, 90, 11], ⟨568, true, (13313/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [47, 58, 86, 7, 83, 11], ⟨689, true, (130283/1000000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (130283/1000000)⟩, ⟨568, true, (13313/100000)⟩, ⟨469, true, (2458/15625)⟩, ⟨456, true, (36301/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨179, true, (121421/1000000)⟩, ⟨378, false, (63817/125000)⟩, ⟨79, true, (55003/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨689, true, (130283/1000000)⟩, ⟨568, true, (13313/100000)⟩, ⟨469, true, (2458/15625)⟩, ⟨456, true, (36301/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨179, true, (121421/1000000)⟩, ⟨378, false, (63817/125000)⟩, ⟨79, true, (55003/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨167, true, (50049/500000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨69, true, (152927/500000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨56, true, (150479/500000)⟩, ⟨45, true, (164839/500000)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (71839/500000)⟩, ⟨789, true, (124181/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨127, true, (1141/10000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (84821167547/151250000000)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (17316487/31375000)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨124, true, (66428832453/151250000000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 17, 19, 22, 23, 24, 25, 27, 30, 32, 33, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 55, 56, 59, 60, 63, 64, 66, 68, 70, 71, 72, 75, 76, 77, 78, 79, 80, 82, 83, 84, 87, 88, 90, 92, 93, 95, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 35, 7, 15, 14, 3, 44], ⟨457, true, (33949/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [5, 36, 8, 16, 61, 43, 21], ⟨478, true, (30527/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 37, 9, 17, 60, 3, 24], ⟨578, true, (6093/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [32, 3, 14, 58, 34, 22], ⟨56, false, (64177/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [30, 41, 50, 52, 53, 47, 2], ⟨467, true, (15249/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [11, 41, 51, 52, 15, 62, 17], ⟨16, true, (130543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [31, 46, 49, 5, 67, 19, 0], ⟨67, true, (67889/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 47, 50, 6, 49, 8, 44], ⟨678, true, (24883/250000)⟩⟩]
def state5 : List Endpoint := [⟨678, true, (24883/250000)⟩, ⟨67, true, (67889/500000)⟩, ⟨16, true, (130543/1000000)⟩, ⟨467, true, (15249/125000)⟩, ⟨56, false, (64177/100000)⟩, ⟨578, true, (6093/31250)⟩, ⟨478, true, (30527/250000)⟩, ⟨457, true, (33949/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [32, 13, 49, 51, 68, 20, 62], ⟨78, true, (21841/62500)⟩⟩, ⟨.polynomial 28, [26, 68, 8], ⟨45, true, (186237/500000)⟩⟩, ⟨.polynomial 29, [41, 69, 7], ⟨78, false, (588519/1000000)⟩⟩, ⟨.polynomial 30, [5, 66, 48], ⟨18, true, (316543/1000000)⟩⟩, ⟨.polynomial 31, [5, 19, 47], ⟨69, true, (10587/31250)⟩⟩, ⟨.polynomial 1, [42, 68, 0], ⟨689, false, (444711/1000000)⟩⟩, ⟨.polynomial 32, [64, 61, 9], ⟨347, true, (38499/125000)⟩⟩, ⟨.polynomial 33, [24, 20, 50], ⟨169, true, (314519/1000000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (314519/1000000)⟩, ⟨347, true, (38499/125000)⟩, ⟨689, false, (444711/1000000)⟩, ⟨69, true, (10587/31250)⟩, ⟨18, true, (316543/1000000)⟩, ⟨78, false, (588519/1000000)⟩, ⟨45, true, (186237/500000)⟩, ⟨78, true, (21841/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [32, 21, 34], ⟨189, true, (2433/6250)⟩⟩, ⟨.polynomial 2, [75, 73, 36, 5, 46], ⟨15, true, (5629/50000)⟩⟩, ⟨.polynomial 3, [77, 72, 37, 9, 49], ⟨79, true, (11663/100000)⟩⟩, ⟨.polynomial 5, [77, 63, 38, 64, 51], ⟨589, true, (108073/1000000)⟩⟩, ⟨.polynomial 35, [75, 4, 7, 57, 6], ⟨16, true, (136621/1000000)⟩⟩, ⟨.polynomial 8, [81, 1, 75, 66, 52], ⟨489, true, (108037/1000000)⟩⟩, ⟨.polynomial 36, [80, 14, 77, 19, 11], ⟨568, true, (74091/500000)⟩⟩, ⟨.polynomial 37, [78, 41, 77, 15, 12], ⟨689, true, (68497/500000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (68497/500000)⟩, ⟨568, true, (74091/500000)⟩, ⟨489, true, (108037/1000000)⟩, ⟨16, true, (136621/1000000)⟩, ⟨589, true, (108073/1000000)⟩, ⟨79, true, (11663/100000)⟩, ⟨15, true, (5629/50000)⟩, ⟨189, true, (2433/6250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [80, 4, 78, 63, 47], ⟨59, true, (21621/200000)⟩⟩, ⟨.polynomial 12, [76, 84, 68, 88, 10, 7, 57], ⟨137, true, (165239/1000000)⟩⟩, ⟨.polynomial 38, [21, 1, 61, 16, 28, 85, 22], ⟨479, true, (97321/1000000)⟩⟩, ⟨.polynomial 13, [19, 2, 3, 86, 62, 85, 23], ⟨789, true, (68593/500000)⟩⟩, ⟨.polynomial 39, [80, 75, 71, 81, 49, 78, 36], ⟨136, true, (100679/1000000)⟩⟩, ⟨.polynomial 14, [17, 2, 83, 72, 85, 27, 52], ⟨47, true, (154643/1000000)⟩⟩, ⟨.polynomial 40, [18, 68, 13, 89, 86, 27, 59], ⟨157, true, (47789/500000)⟩⟩, ⟨.polynomial 15, [76, 88, 89, 74, 91, 0, 63], ⟨178, true, (1809/12500)⟩⟩]
def state8 : List Endpoint := [⟨178, true, (1809/12500)⟩, ⟨157, true, (47789/500000)⟩, ⟨47, true, (154643/1000000)⟩, ⟨136, true, (100679/1000000)⟩, ⟨789, true, (68593/500000)⟩, ⟨479, true, (97321/1000000)⟩, ⟨137, true, (165239/1000000)⟩, ⟨59, true, (21621/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨178, true, (1809/12500)⟩, ⟨157, true, (47789/500000)⟩, ⟨47, true, (154643/1000000)⟩, ⟨136, true, (100679/1000000)⟩, ⟨789, true, (68593/500000)⟩, ⟨137, true, (165239/1000000)⟩, ⟨59, true, (21621/200000)⟩, ⟨689, true, (68497/500000)⟩, ⟨568, true, (74091/500000)⟩, ⟨489, true, (108037/1000000)⟩, ⟨16, true, (136621/1000000)⟩, ⟨589, true, (108073/1000000)⟩, ⟨79, true, (11663/100000)⟩, ⟨15, true, (5629/50000)⟩, ⟨347, true, (38499/125000)⟩, ⟨78, false, (588519/1000000)⟩, ⟨45, true, (186237/500000)⟩, ⟨78, true, (21841/62500)⟩, ⟨678, true, (24883/250000)⟩, ⟨67, true, (67889/500000)⟩, ⟨578, true, (6093/31250)⟩, ⟨457, true, (33949/250000)⟩, ⟨179, true, (121421/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (17316487/31375000)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 22, 23, 24, 25, 29, 31, 37, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 74, 75, 76, 77, 78, 79, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 17, [50, 34, 11, 19, 6, 18, 28], ⟨567, true, (51327/500000)⟩⟩, ⟨.polynomial 41, [17, 5, 42, 13, 53, 37, 31], ⟨479, true, (25069/250000)⟩⟩, ⟨.polynomial 19, [4, 53, 23], ⟨45, true, (383439/1000000)⟩⟩, ⟨.polynomial 20, [5, 15, 1], ⟨49, true, (371549/1000000)⟩⟩, ⟨.polynomial 21, [55, 23, 3], ⟨56, true, (41429/125000)⟩⟩, ⟨.polynomial 42, [35, 52, 13], ⟨56, false, (635313/1000000)⟩⟩, ⟨.polynomial 22, [16, 53, 41], ⟨18, true, (322621/1000000)⟩⟩, ⟨.polynomial 24, [26, 19, 41], ⟨69, true, (5397/15625)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (5397/15625)⟩, ⟨18, true, (322621/1000000)⟩, ⟨56, false, (635313/1000000)⟩, ⟨56, true, (41429/125000)⟩, ⟨49, true, (371549/1000000)⟩, ⟨45, true, (383439/1000000)⟩, ⟨479, true, (25069/250000)⟩, ⟨567, true, (51327/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [55, 36, 15], ⟨69, false, (646501/1000000)⟩⟩, ⟨.polynomial 44, [30, 48, 10], ⟨145, true, (162187/500000)⟩⟩, ⟨.polynomial 45, [49, 8, 32], ⟨149, true, (314697/1000000)⟩⟩, ⟨.polynomial 26, [11, 33, 15], ⟨189, true, (403327/1000000)⟩⟩, ⟨.polynomial 27, [25], ⟨13, true, (5629/50000)⟩⟩, ⟨.polynomial 46, [3], ⟨134, false, (337813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [47, 58, 67, 68, 63, 19, 53], ⟨167, true, (20209/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [9, 14, 34, 66, 67, 56, 53], ⟨478, true, (123053/1000000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (123053/1000000)⟩, ⟨167, true, (20209/200000)⟩, ⟨134, false, (337813/500000)⟩, ⟨13, true, (5629/50000)⟩, ⟨189, true, (403327/1000000)⟩, ⟨149, true, (314697/1000000)⟩, ⟨145, true, (162187/500000)⟩, ⟨69, false, (646501/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [46, 36, 33, 67, 22, 62], ⟨79, true, (116737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [47, 37, 34, 68, 49, 43], ⟨378, false, (509247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [48, 38, 35, 69, 66, 55, 6], ⟨179, true, (125927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [48, 54, 66, 29, 16, 9, 60], ⟨456, true, (19681/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [49, 55, 67, 30, 16, 9, 29], ⟨469, true, (83053/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [12, 55, 4, 40, 18, 1, 61], ⟨457, true, (146417/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [13, 56, 5, 41, 72, 30, 33], ⟨578, true, (199601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [38, 41, 70, 42, 73, 0], ⟨568, true, (9307/62500)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (9307/62500)⟩, ⟨578, true, (199601/1000000)⟩, ⟨457, true, (146417/1000000)⟩, ⟨469, true, (83053/500000)⟩, ⟨456, true, (19681/125000)⟩, ⟨179, true, (125927/1000000)⟩, ⟨378, false, (509247/1000000)⟩, ⟨79, true, (116737/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [39, 42, 71, 43, 70, 28], ⟨689, true, (139049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [53, 0, 17, 72, 55, 31], ⟨56, false, (25319/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [51, 61, 68, 29, 40, 65, 10], ⟨467, true, (63181/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [9, 45, 69, 70, 14, 76, 20], ⟨16, true, (3469/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 29, 67, 6, 81, 23, 0], ⟨67, true, (71771/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 30, 68, 7, 81, 79, 22], ⟨78, true, (178869/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [54, 31, 69, 8, 57, 16], ⟨347, false, (109261/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 32, 70, 9, 69, 7, 66], ⟨678, true, (51051/500000)⟩⟩]
def state12 : List Endpoint := [⟨678, true, (51051/500000)⟩, ⟨347, false, (109261/200000)⟩, ⟨78, true, (178869/500000)⟩, ⟨67, true, (71771/500000)⟩, ⟨16, true, (3469/25000)⟩, ⟨467, true, (63181/500000)⟩, ⟨56, false, (25319/40000)⟩, ⟨689, true, (139049/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨678, true, (51051/500000)⟩, ⟨347, false, (109261/200000)⟩, ⟨78, true, (178869/500000)⟩, ⟨67, true, (71771/500000)⟩, ⟨16, true, (3469/25000)⟩, ⟨467, true, (63181/500000)⟩, ⟨56, false, (25319/40000)⟩, ⟨578, true, (199601/1000000)⟩, ⟨457, true, (146417/1000000)⟩, ⟨469, true, (83053/500000)⟩, ⟨179, true, (125927/1000000)⟩, ⟨79, true, (116737/1000000)⟩, ⟨478, true, (123053/1000000)⟩, ⟨167, true, (20209/200000)⟩, ⟨178, true, (1809/12500)⟩, ⟨47, true, (154643/1000000)⟩, ⟨789, true, (68593/500000)⟩, ⟨59, true, (21621/200000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 15, 16, 17, 32, 34, 36, 38, 55, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [15, 44, 8], ⟨45, true, (19703/50000)⟩⟩, ⟨.polynomial 29, [25, 45, 8], ⟨78, false, (291947/500000)⟩⟩, ⟨.polynomial 30, [6, 42, 30], ⟨18, true, (8119/25000)⟩⟩, ⟨.polynomial 31, [6, 14, 30], ⟨69, true, (353279/1000000)⟩⟩, ⟨.polynomial 1, [26, 44, 0], ⟨689, false, (53777/125000)⟩⟩, ⟨.polynomial 32, [42, 41, 10], ⟨347, true, (156181/500000)⟩⟩, ⟨.polynomial 47, [42, 41, 6], ⟨378, true, (144051/500000)⟩⟩, ⟨.polynomial 33, [20, 17, 34], ⟨169, true, (79993/250000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (79993/250000)⟩, ⟨378, true, (144051/500000)⟩, ⟨347, true, (156181/500000)⟩, ⟨689, false, (53777/125000)⟩, ⟨69, true, (353279/1000000)⟩, ⟨18, true, (8119/25000)⟩, ⟨78, false, (291947/500000)⟩, ⟨45, true, (19703/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [22, 18, 24], ⟨189, true, (407833/1000000)⟩⟩, ⟨.polynomial 2, [52, 50, 26, 6, 31], ⟨15, true, (113691/1000000)⟩⟩, ⟨.polynomial 3, [54, 49, 27, 12, 34], ⟨79, true, (117759/1000000)⟩⟩, ⟨.polynomial 5, [54, 44, 28, 45, 36], ⟨589, true, (108109/1000000)⟩⟩, ⟨.polynomial 35, [52, 4, 8, 40, 7], ⟨16, true, (2274/15625)⟩⟩, ⟨.polynomial 8, [58, 1, 52, 47, 37], ⟨489, true, (108049/1000000)⟩⟩, ⟨.polynomial 36, [57, 14, 54, 21, 12], ⟨568, true, (153147/1000000)⟩⟩, ⟨.polynomial 37, [55, 31, 54, 15, 13], ⟨689, true, (28641/200000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (28641/200000)⟩, ⟨568, true, (153147/1000000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨16, true, (2274/15625)⟩, ⟨589, true, (108109/1000000)⟩, ⟨79, true, (117759/1000000)⟩, ⟨15, true, (113691/1000000)⟩, ⟨189, true, (407833/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [57, 4, 55, 46, 34], ⟨59, true, (10811/100000)⟩⟩, ⟨.polynomial 12, [55, 61, 49, 65, 11, 7, 42], ⟨137, true, (33291/200000)⟩⟩, ⟨.polynomial 38, [23, 1, 45, 17, 27, 62, 24], ⟨479, true, (25971/250000)⟩⟩, ⟨.polynomial 13, [19, 2, 3, 63, 46, 62, 25], ⟨789, true, (28089/200000)⟩⟩, ⟨.polynomial 14, [17, 1, 59, 52, 61, 32, 38], ⟨47, true, (159019/1000000)⟩⟩, ⟨.polynomial 40, [18, 50, 12, 65, 62, 28, 43], ⟨157, true, (9891/100000)⟩⟩, ⟨.polynomial 15, [56, 64, 65, 54, 67, 0, 47], ⟨178, true, (146067/1000000)⟩⟩, ⟨.polynomial 17, [66, 50, 11, 26, 6, 23, 45], ⟨567, true, (20787/200000)⟩⟩]
def state15 : List Endpoint := [⟨567, true, (20787/200000)⟩, ⟨178, true, (146067/1000000)⟩, ⟨157, true, (9891/100000)⟩, ⟨47, true, (159019/1000000)⟩, ⟨789, true, (28089/200000)⟩, ⟨479, true, (25971/250000)⟩, ⟨137, true, (33291/200000)⟩, ⟨59, true, (10811/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [23, 4, 58, 13, 69, 53, 48], ⟨479, true, (2631/25000)⟩⟩, ⟨.polynomial 19, [4, 69, 33], ⟨45, true, (99609/250000)⟩⟩, ⟨.polynomial 20, [5, 15, 1], ⟨49, true, (191009/500000)⟩⟩, ⟨.polynomial 21, [71, 30, 3], ⟨56, true, (340477/1000000)⟩⟩, ⟨.polynomial 42, [52, 68, 13], ⟨56, false, (157587/250000)⟩⟩, ⟨.polynomial 22, [16, 69, 57], ⟨18, true, (20721/62500)⟩⟩, ⟨.polynomial 24, [33, 19, 57], ⟨69, true, (354301/1000000)⟩⟩, ⟨.polynomial 43, [71, 53, 15], ⟨69, false, (64029/100000)⟩⟩]
def state16 : List Endpoint := [⟨69, false, (64029/100000)⟩, ⟨69, true, (354301/1000000)⟩, ⟨18, true, (20721/62500)⟩, ⟨56, false, (157587/250000)⟩, ⟨56, true, (340477/1000000)⟩, ⟨49, true, (191009/500000)⟩, ⟨45, true, (99609/250000)⟩, ⟨479, true, (2631/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [40, 64, 10], ⟨145, true, (338327/1000000)⟩⟩, ⟨.polynomial 45, [65, 8, 43], ⟨149, true, (324167/1000000)⟩⟩, ⟨.polynomial 26, [11, 44, 14], ⟨189, true, (412439/1000000)⟩⟩, ⟨.polynomial 48, [28, 33], ⟨38, true, (123663/1000000)⟩⟩, ⟨.polynomial 46, [3], ⟨134, false, (661673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [63, 74, 83, 84, 79, 19, 69], ⟨167, true, (5059/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [9, 14, 41, 82, 83, 72, 69], ⟨478, true, (30917/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [63, 46, 41, 83, 22, 78], ⟨79, true, (117761/1000000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (117761/1000000)⟩, ⟨478, true, (30917/250000)⟩, ⟨167, true, (5059/50000)⟩, ⟨134, false, (661673/1000000)⟩, ⟨38, true, (123663/1000000)⟩, ⟨189, true, (412439/1000000)⟩, ⟨149, true, (324167/1000000)⟩, ⟨145, true, (338327/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [64, 47, 42, 84, 81, 70, 5], ⟨179, true, (126893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [64, 69, 81, 28, 15, 8, 75], ⟨456, true, (161023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [65, 70, 82, 29, 15, 8, 28], ⟨469, true, (84289/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 70, 3, 46, 17, 1, 76], ⟨457, true, (74937/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 71, 4, 47, 87, 29, 32], ⟨578, true, (201491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [43, 45, 85, 48, 88, 0], ⟨568, true, (19181/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [44, 46, 86, 49, 85, 26], ⟨689, true, (5749/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [69, 0, 16, 87, 71, 30], ⟨56, false, (628299/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, false, (628299/1000000)⟩, ⟨689, true, (5749/40000)⟩, ⟨568, true, (19181/125000)⟩, ⟨578, true, (201491/1000000)⟩, ⟨457, true, (74937/500000)⟩, ⟨469, true, (84289/500000)⟩, ⟨456, true, (161023/1000000)⟩, ⟨179, true, (126893/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨56, false, (628299/1000000)⟩, ⟨568, true, (19181/125000)⟩, ⟨578, true, (201491/1000000)⟩, ⟨457, true, (74937/500000)⟩, ⟨469, true, (84289/500000)⟩, ⟨179, true, (126893/1000000)⟩, ⟨79, true, (117761/1000000)⟩, ⟨478, true, (30917/250000)⟩, ⟨167, true, (5059/50000)⟩, ⟨134, false, (661673/1000000)⟩, ⟨38, true, (123663/1000000)⟩, ⟨18, true, (20721/62500)⟩, ⟨56, true, (340477/1000000)⟩, ⟨567, true, (20787/200000)⟩, ⟨178, true, (146067/1000000)⟩, ⟨157, true, (9891/100000)⟩, ⟨47, true, (159019/1000000)⟩, ⟨789, true, (28089/200000)⟩, ⟨137, true, (33291/200000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨16, true, (2274/15625)⟩, ⟨347, true, (156181/500000)⟩, ⟨347, false, (109261/200000)⟩, ⟨467, true, (63181/500000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked19 : references state18 [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 18, 20, 24, 25, 26, 27, 28, 30, 31, 34, 35, 42, 49, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 24, 43, 44, 45, 18], ⟨136, true, (101319/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [28, 36, 43, 0, 23, 40, 8], ⟨467, true, (127069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 17, 41, 5, 55, 14, 23], ⟨67, true, (147069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [29, 18, 42, 6, 55, 53, 14], ⟨78, true, (360341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [30, 19, 43, 7, 32, 13], ⟨347, false, (266549/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 20, 44, 8, 43, 6, 40], ⟨678, true, (2571/25000)⟩⟩, ⟨.polynomial 28, [22, 57, 9], ⟨45, true, (401893/1000000)⟩⟩, ⟨.polynomial 49, [58, 4, 20], ⟨56, true, (86001/250000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (86001/250000)⟩, ⟨45, true, (401893/1000000)⟩, ⟨678, true, (2571/25000)⟩, ⟨347, false, (266549/500000)⟩, ⟨78, true, (360341/1000000)⟩, ⟨67, true, (147069/1000000)⟩, ⟨467, true, (127069/1000000)⟩, ⟨136, true, (101319/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [39, 59, 10], ⟨78, false, (145501/250000)⟩⟩, ⟨.polynomial 31, [6, 15, 43], ⟨69, true, (35783/100000)⟩⟩, ⟨.polynomial 1, [39, 57, 0], ⟨689, false, (85133/200000)⟩⟩, ⟨.polynomial 32, [55, 54, 9], ⟨347, true, (313069/1000000)⟩⟩, ⟨.polynomial 47, [55, 54, 6], ⟨378, true, (7221/25000)⟩⟩, ⟨.polynomial 33, [21, 18, 47], ⟨169, true, (321073/1000000)⟩⟩, ⟨.polynomial 34, [28, 19, 31], ⟨189, true, (82681/200000)⟩⟩, ⟨.polynomial 50, [69, 62, 25, 7, 46], ⟨36, true, (93567/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (93567/1000000)⟩, ⟨189, true, (82681/200000)⟩, ⟨169, true, (321073/1000000)⟩, ⟨378, true, (7221/25000)⟩, ⟨347, true, (313069/1000000)⟩, ⟨689, false, (85133/200000)⟩, ⟨69, true, (35783/100000)⟩, ⟨78, false, (145501/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [66, 64, 35, 27, 45], ⟨15, true, (114529/1000000)⟩⟩, ⟨.polynomial 3, [68, 63, 36, 13, 48], ⟨79, true, (59041/500000)⟩⟩, ⟨.polynomial 5, [68, 58, 37, 59, 50], ⟨589, true, (10811/100000)⟩⟩, ⟨.polynomial 35, [66, 5, 9, 54, 8], ⟨16, true, (148327/1000000)⟩⟩, ⟨.polynomial 36, [70, 14, 67, 22, 11], ⟨568, true, (77413/500000)⟩⟩, ⟨.polynomial 37, [68, 38, 67, 15, 12], ⟨689, true, (145071/1000000)⟩⟩, ⟨.polynomial 12, [67, 73, 61, 76, 10, 5, 54], ⟨137, true, (20869/125000)⟩⟩, ⟨.polynomial 38, [21, 42, 57, 16, 27, 74, 23], ⟨479, true, (1661/15625)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (1661/15625)⟩, ⟨137, true, (20869/125000)⟩, ⟨689, true, (145071/1000000)⟩, ⟨568, true, (77413/500000)⟩, ⟨16, true, (148327/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨79, true, (59041/500000)⟩, ⟨15, true, (114529/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [18, 43, 2, 75, 58, 74, 24], ⟨789, true, (141893/1000000)⟩⟩, ⟨.polynomial 14, [36, 1, 71, 64, 73, 32, 50], ⟨47, true, (32257/200000)⟩⟩, ⟨.polynomial 40, [37, 62, 11, 77, 74, 28, 55], ⟨157, true, (5021/50000)⟩⟩, ⟨.polynomial 15, [68, 76, 77, 66, 79, 0, 59], ⟨178, true, (73339/500000)⟩⟩, ⟨.polynomial 17, [78, 62, 9, 25, 47, 22, 57], ⟨567, true, (104461/1000000)⟩⟩, ⟨.polynomial 41, [22, 4, 70, 11, 81, 65, 60], ⟨479, true, (107193/1000000)⟩⟩, ⟨.polynomial 19, [4, 81, 33], ⟨45, true, (404159/1000000)⟩⟩, ⟨.polynomial 20, [5, 13, 1], ⟨49, true, (1208/3125)⟩⟩]
def state22 : List Endpoint := [⟨49, true, (1208/3125)⟩, ⟨45, true, (404159/1000000)⟩, ⟨479, true, (107193/1000000)⟩, ⟨567, true, (104461/1000000)⟩, ⟨178, true, (73339/500000)⟩, ⟨157, true, (5021/50000)⟩, ⟨47, true, (32257/200000)⟩, ⟨789, true, (141893/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [83, 29, 3], ⟨56, true, (34453/100000)⟩⟩, ⟨.polynomial 22, [13, 80, 68], ⟨18, true, (334327/1000000)⟩⟩, ⟨.polynomial 24, [31, 16, 68], ⟨69, true, (358151/1000000)⟩⟩, ⟨.polynomial 43, [82, 64, 13], ⟨69, false, (79803/125000)⟩⟩, ⟨.polynomial 44, [39, 75, 9], ⟨145, true, (171647/500000)⟩⟩, ⟨.polynomial 45, [76, 7, 42], ⟨149, true, (163543/500000)⟩⟩, ⟨.polynomial 26, [10, 43, 13], ⟨189, true, (51933/125000)⟩⟩, ⟨.polynomial 48, [26, 30], ⟨38, true, (124513/1000000)⟩⟩]
def state23 : List Endpoint := [⟨38, true, (124513/1000000)⟩, ⟨189, true, (51933/125000)⟩, ⟨149, true, (163543/500000)⟩, ⟨145, true, (171647/500000)⟩, ⟨69, false, (79803/125000)⟩, ⟨69, true, (358151/1000000)⟩, ⟨18, true, (334327/1000000)⟩, ⟨56, true, (34453/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨38, true, (124513/1000000)⟩, ⟨189, true, (51933/125000)⟩, ⟨149, true, (163543/500000)⟩, ⟨145, true, (171647/500000)⟩, ⟨69, false, (79803/125000)⟩, ⟨69, true, (358151/1000000)⟩, ⟨18, true, (334327/1000000)⟩, ⟨56, true, (34453/100000)⟩, ⟨49, true, (1208/3125)⟩, ⟨45, true, (404159/1000000)⟩, ⟨567, true, (104461/1000000)⟩, ⟨178, true, (73339/500000)⟩, ⟨157, true, (5021/50000)⟩, ⟨47, true, (32257/200000)⟩, ⟨789, true, (141893/1000000)⟩, ⟨137, true, (20869/125000)⟩, ⟨568, true, (77413/500000)⟩, ⟨16, true, (148327/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨79, true, (59041/500000)⟩, ⟨36, true, (93567/1000000)⟩, ⟨347, true, (313069/1000000)⟩, ⟨78, false, (145501/250000)⟩, ⟨678, true, (2571/25000)⟩, ⟨347, false, (266549/500000)⟩, ⟨78, true, (360341/1000000)⟩, ⟨67, true, (147069/1000000)⟩, ⟨467, true, (127069/1000000)⟩, ⟨56, false, (628299/1000000)⟩, ⟨578, true, (201491/1000000)⟩, ⟨59, true, (10811/100000)⟩, ⟨489, true, (108049/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 24, 28, 31, 34, 35, 36, 37, 38, 40, 42, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 46, [3], ⟨134, false, (328353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [41, 52, 61, 21, 57, 16, 47], ⟨167, true, (25309/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [30, 12, 28, 60, 61, 50, 47], ⟨478, true, (30981/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [41, 32, 28, 61, 58, 47, 4], ⟨179, true, (63607/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [41, 46, 58, 21, 13, 7, 52], ⟨456, true, (162343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [42, 47, 59, 22, 13, 7, 36], ⟨469, true, (339/2000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 47, 25, 32, 15, 1, 53], ⟨457, true, (9447/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 48, 26, 33, 64, 23, 25], ⟨578, true, (202097/1000000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (202097/1000000)⟩, ⟨457, true, (9447/62500)⟩, ⟨469, true, (339/2000)⟩, ⟨456, true, (162343/1000000)⟩, ⟨179, true, (63607/500000)⟩, ⟨478, true, (30981/250000)⟩, ⟨167, true, (25309/250000)⟩, ⟨134, false, (328353/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [30, 31, 62, 34, 65, 0], ⟨568, true, (154923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 32, 63, 35, 62, 23], ⟨689, true, (145303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [46, 0, 15, 64, 48, 40], ⟨56, false, (626721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [35, 38, 61, 62, 63, 26], ⟨136, true, (25979/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [46, 54, 61, 0, 33, 58, 9], ⟨467, true, (63659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 25, 59, 6, 73, 20, 30], ⟨67, true, (29717/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 26, 60, 7, 73, 71, 20], ⟨78, true, (361197/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 27, 61, 8, 50, 14], ⟨347, false, (8251/15625)⟩⟩]
def state25 : List Endpoint := [⟨347, false, (8251/15625)⟩, ⟨78, true, (361197/1000000)⟩, ⟨67, true, (29717/200000)⟩, ⟨467, true, (63659/500000)⟩, ⟨136, true, (25979/250000)⟩, ⟨56, false, (626721/1000000)⟩, ⟨689, true, (145303/1000000)⟩, ⟨568, true, (154923/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [49, 28, 62, 9, 61, 7, 58], ⟨678, true, (2577/25000)⟩⟩, ⟨.polynomial 28, [30, 75, 10], ⟨45, true, (405437/1000000)⟩⟩, ⟨.polynomial 49, [76, 4, 28], ⟨56, true, (173023/500000)⟩⟩, ⟨.polynomial 29, [57, 77, 11], ⟨78, false, (290699/500000)⟩⟩, ⟨.polynomial 31, [6, 39, 61], ⟨69, true, (359667/1000000)⟩⟩, ⟨.polynomial 1, [57, 75, 0], ⟨689, false, (105957/250000)⟩⟩, ⟨.polynomial 32, [73, 72, 9], ⟨347, true, (156659/500000)⟩⟩, ⟨.polynomial 47, [73, 72, 6], ⟨378, true, (7227/25000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (7227/25000)⟩, ⟨347, true, (156659/500000)⟩, ⟨689, false, (105957/250000)⟩, ⟨69, true, (359667/1000000)⟩, ⟨78, false, (290699/500000)⟩, ⟨56, true, (173023/500000)⟩, ⟨45, true, (405437/1000000)⟩, ⟨678, true, (2577/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [22, 20, 65], ⟨169, true, (6429/20000)⟩⟩, ⟨.polynomial 34, [36, 21, 39], ⟨189, true, (83157/200000)⟩⟩, ⟨.polynomial 50, [87, 80, 26, 7, 64], ⟨36, true, (94191/1000000)⟩⟩, ⟨.polynomial 2, [84, 82, 57, 33, 63], ⟨15, true, (114873/1000000)⟩⟩, ⟨.polynomial 3, [86, 81, 58, 13, 66], ⟨79, true, (118187/1000000)⟩⟩, ⟨.polynomial 35, [83, 4, 8, 71, 7], ⟨16, true, (9341/62500)⟩⟩, ⟨.polynomial 36, [87, 13, 84, 22, 10], ⟨568, true, (155371/1000000)⟩⟩, ⟨.polynomial 37, [85, 45, 84, 14, 11], ⟨689, true, (145741/1000000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (145741/1000000)⟩, ⟨568, true, (155371/1000000)⟩, ⟨16, true, (9341/62500)⟩, ⟨79, true, (118187/1000000)⟩, ⟨15, true, (114873/1000000)⟩, ⟨36, true, (94191/1000000)⟩, ⟨189, true, (83157/200000)⟩, ⟨169, true, (6429/20000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨689, true, (145741/1000000)⟩, ⟨568, true, (155371/1000000)⟩, ⟨16, true, (9341/62500)⟩, ⟨79, true, (118187/1000000)⟩, ⟨15, true, (114873/1000000)⟩, ⟨36, true, (94191/1000000)⟩, ⟨189, true, (83157/200000)⟩, ⟨378, true, (7227/25000)⟩, ⟨347, true, (156659/500000)⟩, ⟨78, false, (290699/500000)⟩, ⟨45, true, (405437/1000000)⟩, ⟨678, true, (2577/25000)⟩, ⟨347, false, (8251/15625)⟩, ⟨78, true, (361197/1000000)⟩, ⟨67, true, (29717/200000)⟩, ⟨467, true, (63659/500000)⟩, ⟨56, false, (626721/1000000)⟩, ⟨578, true, (202097/1000000)⟩, ⟨457, true, (9447/62500)⟩, ⟨469, true, (339/2000)⟩, ⟨179, true, (63607/500000)⟩, ⟨478, true, (30981/250000)⟩, ⟨18, true, (334327/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 28, 29, 38, 50, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [45, 51, 39, 54, 8, 4, 32], ⟨137, true, (3343/20000)⟩⟩, ⟨.polynomial 38, [16, 25, 35, 11, 20, 52, 17], ⟨479, true, (53639/500000)⟩⟩, ⟨.polynomial 13, [13, 26, 2, 53, 36, 52, 18], ⟨789, true, (142391/1000000)⟩⟩, ⟨.polynomial 14, [25, 1, 49, 42, 51, 24, 28], ⟨47, true, (162221/1000000)⟩⟩, ⟨.polynomial 40, [26, 40, 10, 55, 52, 21, 33], ⟨157, true, (101033/1000000)⟩⟩, ⟨.polynomial 15, [46, 54, 55, 44, 57, 0, 37], ⟨178, true, (73463/500000)⟩⟩, ⟨.polynomial 17, [56, 40, 29, 20, 30, 17, 35], ⟨567, true, (104677/1000000)⟩⟩, ⟨.polynomial 41, [17, 4, 48, 10, 59, 43, 38], ⟨479, true, (13501/125000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (13501/125000)⟩, ⟨567, true, (104677/1000000)⟩, ⟨178, true, (73463/500000)⟩, ⟨157, true, (101033/1000000)⟩, ⟨47, true, (162221/1000000)⟩, ⟨789, true, (142391/1000000)⟩, ⟨479, true, (53639/500000)⟩, ⟨137, true, (3343/20000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [4, 59, 26], ⟨45, true, (406373/1000000)⟩⟩, ⟨.polynomial 21, [60, 23, 2], ⟨56, true, (173131/500000)⟩⟩, ⟨.polynomial 22, [12, 57, 45], ⟨18, true, (10483/31250)⟩⟩, ⟨.polynomial 24, [25, 14, 45], ⟨69, true, (89943/250000)⟩⟩, ⟨.polynomial 43, [59, 41, 12], ⟨69, false, (318877/500000)⟩⟩, ⟨.polynomial 44, [31, 52, 8], ⟨145, true, (69037/200000)⟩⟩, ⟨.polynomial 26, [8, 34, 11], ⟨189, true, (416531/1000000)⟩⟩, ⟨.polynomial 48, [22, 24], ⟨38, true, (31197/250000)⟩⟩]
def state29 : List Endpoint := [⟨38, true, (31197/250000)⟩, ⟨189, true, (416531/1000000)⟩, ⟨145, true, (69037/200000)⟩, ⟨69, false, (318877/500000)⟩, ⟨69, true, (89943/250000)⟩, ⟨18, true, (10483/31250)⟩, ⟨56, true, (173131/500000)⟩, ⟨45, true, (406373/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [2], ⟨134, false, (130963/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [50, 61, 70, 22, 66, 16, 56], ⟨167, true, (50629/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 11, 32, 69, 70, 59, 56], ⟨478, true, (62033/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [50, 36, 32, 70, 67, 56, 4], ⟨179, true, (3979/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [50, 55, 67, 22, 11, 6, 61], ⟨456, true, (3257/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 55, 24, 35, 12, 0, 61], ⟨457, true, (151641/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 56, 25, 36, 72, 23, 45], ⟨578, true, (40461/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [32, 34, 70, 37, 73, 0], ⟨568, true, (38851/250000)⟩⟩]
def state30 : List Endpoint := [⟨568, true, (38851/250000)⟩, ⟨578, true, (40461/200000)⟩, ⟨457, true, (151641/1000000)⟩, ⟨456, true, (3257/20000)⟩, ⟨179, true, (3979/31250)⟩, ⟨478, true, (62033/500000)⟩, ⟨167, true, (50629/500000)⟩, ⟨134, false, (130963/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [33, 35, 71, 38, 70, 21], ⟨689, true, (7291/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [54, 0, 13, 72, 56, 49], ⟨56, false, (156551/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [38, 41, 69, 70, 71, 25], ⟨136, true, (104941/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [54, 62, 69, 0, 35, 66, 8], ⟨467, true, (127419/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 23, 67, 6, 81, 18, 30], ⟨67, true, (74607/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 24, 68, 7, 81, 79, 18], ⟨78, true, (45193/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [56, 25, 69, 8, 58, 13], ⟨347, false, (526111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [57, 26, 70, 9, 69, 7, 66], ⟨678, true, (51579/500000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (51579/500000)⟩, ⟨347, false, (526111/1000000)⟩, ⟨78, true, (45193/125000)⟩, ⟨67, true, (74607/500000)⟩, ⟨467, true, (127419/1000000)⟩, ⟨136, true, (104941/1000000)⟩, ⟨56, false, (156551/250000)⟩, ⟨689, true, (7291/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨678, true, (51579/500000)⟩, ⟨347, false, (526111/1000000)⟩, ⟨78, true, (45193/125000)⟩, ⟨67, true, (74607/500000)⟩, ⟨467, true, (127419/1000000)⟩, ⟨56, false, (156551/250000)⟩, ⟨578, true, (40461/200000)⟩, ⟨457, true, (151641/1000000)⟩, ⟨179, true, (3979/31250)⟩, ⟨478, true, (62033/500000)⟩, ⟨167, true, (50629/500000)⟩, ⟨38, true, (31197/250000)⟩, ⟨18, true, (10483/31250)⟩, ⟨479, true, (13501/125000)⟩, ⟨567, true, (104677/1000000)⟩, ⟨178, true, (73463/500000)⟩, ⟨47, true, (162221/1000000)⟩, ⟨789, true, (142391/1000000)⟩, ⟨79, true, (118187/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 9, 10, 12, 13, 14, 16, 21, 24, 25, 26, 28, 29, 35, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [16, 47, 7], ⟨45, true, (203431/500000)⟩⟩, ⟨.polynomial 49, [48, 4, 15], ⟨56, true, (346891/1000000)⟩⟩, ⟨.polynomial 29, [29, 49, 8], ⟨78, false, (58119/100000)⟩⟩, ⟨.polynomial 31, [6, 21, 33], ⟨69, true, (360401/1000000)⟩⟩, ⟨.polynomial 1, [29, 47, 0], ⟨689, false, (211547/500000)⟩⟩, ⟨.polynomial 32, [45, 44, 9], ⟨347, true, (313419/1000000)⟩⟩, ⟨.polynomial 47, [45, 44, 6], ⟨378, true, (144579/500000)⟩⟩, ⟨.polynomial 33, [17, 15, 37], ⟨169, true, (160793/500000)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (160793/500000)⟩, ⟨378, true, (144579/500000)⟩, ⟨347, true, (313419/1000000)⟩, ⟨689, false, (211547/500000)⟩, ⟨69, true, (360401/1000000)⟩, ⟨78, false, (58119/100000)⟩, ⟨56, true, (346891/1000000)⟩, ⟨45, true, (203431/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [23, 16, 25], ⟨189, true, (83329/200000)⟩⟩, ⟨.polynomial 50, [59, 52, 20, 7, 36], ⟨36, true, (4721/50000)⟩⟩, ⟨.polynomial 2, [56, 54, 30, 22, 35], ⟨15, true, (28753/250000)⟩⟩, ⟨.polynomial 3, [58, 53, 31, 13, 38], ⟨79, true, (11823/100000)⟩⟩, ⟨.polynomial 35, [55, 4, 8, 43, 7], ⟨16, true, (149907/1000000)⟩⟩, ⟨.polynomial 36, [59, 13, 56, 19, 10], ⟨568, true, (155553/1000000)⟩⟩, ⟨.polynomial 37, [57, 31, 56, 14, 11], ⟨689, true, (72983/500000)⟩⟩, ⟨.polynomial 12, [56, 62, 50, 65, 9, 4, 43], ⟨137, true, (16723/100000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (16723/100000)⟩, ⟨689, true, (72983/500000)⟩, ⟨568, true, (155553/1000000)⟩, ⟨16, true, (149907/1000000)⟩, ⟨79, true, (11823/100000)⟩, ⟨15, true, (28753/250000)⟩, ⟨36, true, (4721/50000)⟩, ⟨189, true, (83329/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [16, 36, 1, 63, 46, 62, 21], ⟨789, true, (35639/250000)⟩⟩, ⟨.polynomial 14, [29, 30, 59, 52, 61, 26, 38], ⟨47, true, (162771/1000000)⟩⟩, ⟨.polynomial 40, [30, 50, 9, 65, 62, 24, 43], ⟨157, true, (50633/500000)⟩⟩, ⟨.polynomial 15, [56, 64, 65, 54, 67, 0, 47], ⟨178, true, (7351/50000)⟩⟩, ⟨.polynomial 17, [66, 50, 39, 23, 40, 20, 45], ⟨567, true, (20953/200000)⟩⟩, ⟨.polynomial 41, [20, 4, 58, 9, 69, 53, 48], ⟨479, true, (108321/1000000)⟩⟩, ⟨.polynomial 19, [4, 69, 29], ⟨45, true, (101853/250000)⟩⟩, ⟨.polynomial 21, [70, 26, 2], ⟨56, true, (346979/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (346979/1000000)⟩, ⟨45, true, (101853/250000)⟩, ⟨479, true, (108321/1000000)⟩, ⟨567, true, (20953/200000)⟩, ⟨178, true, (7351/50000)⟩, ⟨157, true, (50633/500000)⟩, ⟨47, true, (162771/1000000)⟩, ⟨789, true, (35639/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [11, 67, 55], ⟨18, true, (335907/1000000)⟩⟩, ⟨.polynomial 24, [28, 13, 55], ⟨69, true, (90111/250000)⟩⟩, ⟨.polynomial 43, [69, 51, 11], ⟨69, false, (637529/1000000)⟩⟩, ⟨.polynomial 44, [34, 62, 8], ⟨145, true, (345907/1000000)⟩⟩, ⟨.polynomial 26, [8, 36, 11], ⟨189, true, (52113/125000)⟩⟩, ⟨.polynomial 48, [22, 26], ⟨38, true, (1561/12500)⟩⟩, ⟨.polynomial 46, [2], ⟨134, false, (654093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 71, 80, 21, 76, 15, 66], ⟨167, true, (101267/1000000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (101267/1000000)⟩, ⟨134, false, (654093/1000000)⟩, ⟨38, true, (1561/12500)⟩, ⟨189, true, (52113/125000)⟩, ⟨145, true, (345907/1000000)⟩, ⟨69, false, (637529/1000000)⟩, ⟨69, true, (90111/250000)⟩, ⟨18, true, (335907/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 11, 35, 79, 80, 69, 66], ⟨478, true, (62059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 39, 35, 80, 77, 66, 4], ⟨179, true, (127367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [60, 65, 77, 21, 11, 6, 71], ⟨456, true, (40767/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 65, 23, 38, 12, 0, 71], ⟨457, true, (151859/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 66, 24, 39, 82, 22, 55], ⟨578, true, (1619/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [34, 37, 80, 40, 83, 0], ⟨568, true, (38891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [35, 38, 81, 41, 80, 21], ⟨689, true, (18249/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [64, 0, 13, 82, 66, 59], ⟨56, false, (39127/62500)⟩⟩]
def state36 : List Endpoint := [⟨56, false, (39127/62500)⟩, ⟨689, true, (18249/125000)⟩, ⟨568, true, (38891/250000)⟩, ⟨578, true, (1619/8000)⟩, ⟨457, true, (151859/1000000)⟩, ⟨456, true, (40767/250000)⟩, ⟨179, true, (127367/1000000)⟩, ⟨478, true, (62059/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨56, false, (39127/62500)⟩, ⟨568, true, (38891/250000)⟩, ⟨578, true, (1619/8000)⟩, ⟨457, true, (151859/1000000)⟩, ⟨179, true, (127367/1000000)⟩, ⟨478, true, (62059/500000)⟩, ⟨167, true, (101267/1000000)⟩, ⟨134, false, (654093/1000000)⟩, ⟨38, true, (1561/12500)⟩, ⟨18, true, (335907/1000000)⟩, ⟨56, true, (346979/1000000)⟩, ⟨479, true, (108321/1000000)⟩, ⟨567, true, (20953/200000)⟩, ⟨178, true, (7351/50000)⟩, ⟨157, true, (50633/500000)⟩, ⟨47, true, (162771/1000000)⟩, ⟨789, true, (35639/250000)⟩, ⟨137, true, (16723/100000)⟩, ⟨16, true, (149907/1000000)⟩, ⟨79, true, (11823/100000)⟩, ⟨347, true, (313419/1000000)⟩, ⟨347, false, (526111/1000000)⟩, ⟨467, true, (127419/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked37 : references state36 [0, 2, 3, 4, 6, 7, 8, 9, 10, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 34, 41, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [21, 22, 43, 44, 45, 17], ⟨136, true, (21069/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [28, 36, 43, 0, 21, 40, 6], ⟨467, true, (127459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 16, 41, 5, 55, 12, 20], ⟨67, true, (4671/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [29, 17, 42, 6, 55, 53, 12], ⟨78, true, (72337/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [30, 18, 43, 7, 32, 11], ⟨347, false, (525367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 19, 44, 8, 43, 6, 40], ⟨678, true, (6449/62500)⟩⟩, ⟨.polynomial 28, [21, 57, 9], ⟨45, true, (40763/100000)⟩⟩, ⟨.polynomial 49, [58, 4, 19], ⟨56, true, (347237/1000000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (347237/1000000)⟩, ⟨45, true, (40763/100000)⟩, ⟨678, true, (6449/62500)⟩, ⟨347, false, (525367/1000000)⟩, ⟨78, true, (72337/200000)⟩, ⟨67, true, (4671/31250)⟩, ⟨467, true, (127459/1000000)⟩, ⟨136, true, (21069/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [39, 59, 10], ⟨78, false, (1816/3125)⟩⟩, ⟨.polynomial 31, [6, 28, 43], ⟨69, true, (180351/500000)⟩⟩, ⟨.polynomial 1, [39, 57, 0], ⟨689, false, (422793/1000000)⟩⟩, ⟨.polynomial 32, [55, 54, 9], ⟨347, true, (313459/1000000)⟩⟩, ⟨.polynomial 47, [55, 54, 6], ⟨378, true, (9037/31250)⟩⟩, ⟨.polynomial 33, [19, 17, 47], ⟨169, true, (160817/500000)⟩⟩, ⟨.polynomial 34, [27, 18, 30], ⟨189, true, (416943/1000000)⟩⟩, ⟨.polynomial 50, [69, 62, 23, 7, 46], ⟨36, true, (18901/200000)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (18901/200000)⟩, ⟨189, true, (416943/1000000)⟩, ⟨169, true, (160817/500000)⟩, ⟨378, true, (9037/31250)⟩, ⟨347, true, (313459/1000000)⟩, ⟨689, false, (422793/1000000)⟩, ⟨69, true, (180351/500000)⟩, ⟨78, false, (1816/3125)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 2, [66, 64, 40, 25, 45], ⟨15, true, (28767/250000)⟩⟩, ⟨.polynomial 3, [68, 63, 41, 13, 48], ⟨79, true, (14781/125000)⟩⟩, ⟨.polynomial 35, [65, 4, 8, 53, 7], ⟨16, true, (15009/100000)⟩⟩, ⟨.polynomial 36, [69, 13, 66, 21, 10], ⟨568, true, (77807/500000)⟩⟩, ⟨.polynomial 37, [67, 36, 66, 14, 11], ⟨689, true, (146041/1000000)⟩⟩, ⟨.polynomial 12, [66, 72, 60, 75, 9, 4, 53], ⟨137, true, (83631/500000)⟩⟩, ⟨.polynomial 13, [16, 46, 1, 73, 56, 72, 22], ⟨789, true, (14261/100000)⟩⟩, ⟨.polynomial 14, [32, 34, 69, 62, 71, 28, 48], ⟨47, true, (163001/1000000)⟩⟩]
def state39 : List Endpoint := [⟨47, true, (163001/1000000)⟩, ⟨789, true, (14261/100000)⟩, ⟨137, true, (83631/500000)⟩, ⟨689, true, (146041/1000000)⟩, ⟨568, true, (77807/500000)⟩, ⟨16, true, (15009/100000)⟩, ⟨79, true, (14781/125000)⟩, ⟨15, true, (28767/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [33, 60, 9, 75, 72, 26, 53], ⟨157, true, (101353/1000000)⟩⟩, ⟨.polynomial 15, [66, 74, 75, 64, 77, 0, 57], ⟨178, true, (29411/200000)⟩⟩, ⟨.polynomial 17, [76, 60, 49, 23, 50, 20, 55], ⟨567, true, (131/1250)⟩⟩, ⟨.polynomial 41, [20, 4, 68, 9, 79, 63, 58], ⟨479, true, (108473/1000000)⟩⟩, ⟨.polynomial 19, [4, 79, 31], ⟨45, true, (20393/50000)⟩⟩, ⟨.polynomial 21, [80, 26, 2], ⟨56, true, (43409/125000)⟩⟩, ⟨.polynomial 22, [11, 77, 65], ⟨18, true, (33609/100000)⟩⟩, ⟨.polynomial 24, [28, 13, 65], ⟨69, true, (4509/12500)⟩⟩]
def state40 : List Endpoint := [⟨69, true, (4509/12500)⟩, ⟨18, true, (33609/100000)⟩, ⟨56, true, (43409/125000)⟩, ⟨45, true, (20393/50000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨567, true, (131/1250)⟩, ⟨178, true, (29411/200000)⟩, ⟨157, true, (101353/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [79, 61, 11], ⟨69, false, (318727/500000)⟩⟩, ⟨.polynomial 44, [36, 72, 8], ⟨145, true, (86553/250000)⟩⟩, ⟨.polynomial 26, [8, 38, 11], ⟨189, true, (52129/125000)⟩⟩, ⟨.polynomial 48, [22, 26], ⟨38, true, (124911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [69, 80, 89, 20, 85, 14, 75], ⟨167, true, (10127/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 10, 34, 88, 89, 78, 75], ⟨478, true, (124137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 40, 34, 89, 86, 75, 3], ⟨179, true, (127381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [69, 74, 86, 20, 10, 5, 80], ⟨456, true, (163161/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (163161/1000000)⟩, ⟨179, true, (127381/1000000)⟩, ⟨478, true, (124137/1000000)⟩, ⟨167, true, (10127/100000)⟩, ⟨38, true, (124911/1000000)⟩, ⟨189, true, (52129/125000)⟩, ⟨145, true, (86553/250000)⟩, ⟨69, false, (318727/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨456, true, (163161/1000000)⟩, ⟨179, true, (127381/1000000)⟩, ⟨478, true, (124137/1000000)⟩, ⟨167, true, (10127/100000)⟩, ⟨38, true, (124911/1000000)⟩, ⟨69, false, (318727/500000)⟩, ⟨69, true, (4509/12500)⟩, ⟨18, true, (33609/100000)⟩, ⟨56, true, (43409/125000)⟩, ⟨45, true, (20393/50000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨567, true, (131/1250)⟩, ⟨178, true, (29411/200000)⟩, ⟨157, true, (101353/1000000)⟩, ⟨47, true, (163001/1000000)⟩, ⟨789, true, (14261/100000)⟩, ⟨137, true, (83631/500000)⟩, ⟨568, true, (77807/500000)⟩, ⟨16, true, (15009/100000)⟩, ⟨79, true, (14781/125000)⟩, ⟨347, true, (313459/1000000)⟩, ⟨78, false, (1816/3125)⟩, ⟨678, true, (6449/62500)⟩, ⟨347, false, (525367/1000000)⟩, ⟨67, true, (4671/31250)⟩, ⟨467, true, (127459/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨138, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 28, 31, 34, 35, 37, 38, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [5, 36, 19, 24, 9, 0, 42], ⟨457, true, (3039/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 37, 20, 25, 53, 18, 27], ⟨578, true, (202399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [23, 24, 51, 26, 54, 0], ⟨568, true, (77809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [24, 25, 52, 27, 51, 18], ⟨689, true, (146049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [35, 0, 10, 53, 37, 31], ⟨56, false, (25039/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [28, 30, 50, 51, 52, 21], ⟨136, true, (211/2000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [36, 43, 50, 0, 26, 47, 8], ⟨467, true, (63737/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 20, 48, 6, 62, 15, 25], ⟨67, true, (74789/500000)⟩⟩]
def state42 : List Endpoint := [⟨67, true, (74789/500000)⟩, ⟨467, true, (63737/500000)⟩, ⟨136, true, (211/2000)⟩, ⟨56, false, (25039/40000)⟩, ⟨689, true, (146049/1000000)⟩, ⟨568, true, (77809/500000)⟩, ⟨578, true, (202399/1000000)⟩, ⟨457, true, (3039/20000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [37, 21, 49, 7, 62, 60, 15], ⟨78, true, (361743/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 22, 50, 8, 49, 6, 46], ⟨678, true, (103193/1000000)⟩⟩, ⟨.polynomial 28, [24, 63, 9], ⟨45, true, (407951/1000000)⟩⟩, ⟨.polynomial 49, [64, 3, 22], ⟨56, true, (173689/500000)⟩⟩, ⟨.polynomial 29, [45, 65, 10], ⟨78, false, (72637/125000)⟩⟩, ⟨.polynomial 31, [5, 32, 49], ⟨69, true, (180413/500000)⟩⟩, ⟨.polynomial 1, [45, 63, 0], ⟨689, false, (422669/1000000)⟩⟩, ⟨.polynomial 32, [61, 60, 8], ⟨347, true, (156737/500000)⟩⟩]
def state43 : List Endpoint := [⟨347, true, (156737/500000)⟩, ⟨689, false, (422669/1000000)⟩, ⟨69, true, (180413/500000)⟩, ⟨78, false, (72637/125000)⟩, ⟨56, true, (173689/500000)⟩, ⟨45, true, (407951/1000000)⟩, ⟨678, true, (103193/1000000)⟩, ⟨78, true, (361743/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [19, 17, 52], ⟨169, true, (321651/1000000)⟩⟩, ⟨.polynomial 34, [29, 18, 32], ⟨189, true, (208523/500000)⟩⟩, ⟨.polynomial 50, [74, 67, 22, 6, 51], ⟨36, true, (47269/500000)⟩⟩, ⟨.polynomial 2, [71, 69, 46, 26, 50], ⟨15, true, (115091/1000000)⟩⟩, ⟨.polynomial 3, [73, 68, 47, 11, 53], ⟨79, true, (23651/200000)⟩⟩, ⟨.polynomial 35, [70, 4, 7, 58, 6], ⟨16, true, (30033/200000)⟩⟩, ⟨.polynomial 36, [74, 12, 71, 20, 9], ⟨568, true, (31127/200000)⟩⟩, ⟨.polynomial 37, [72, 38, 71, 13, 10], ⟨689, true, (73033/500000)⟩⟩]
def state44 : List Endpoint := [⟨689, true, (73033/500000)⟩, ⟨568, true, (31127/200000)⟩, ⟨16, true, (30033/200000)⟩, ⟨79, true, (23651/200000)⟩, ⟨15, true, (115091/1000000)⟩, ⟨36, true, (47269/500000)⟩, ⟨189, true, (208523/500000)⟩, ⟨169, true, (321651/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨689, true, (73033/500000)⟩, ⟨568, true, (31127/200000)⟩, ⟨16, true, (30033/200000)⟩, ⟨79, true, (23651/200000)⟩, ⟨15, true, (115091/1000000)⟩, ⟨36, true, (47269/500000)⟩, ⟨189, true, (208523/500000)⟩, ⟨347, true, (156737/500000)⟩, ⟨78, false, (72637/125000)⟩, ⟨45, true, (407951/1000000)⟩, ⟨678, true, (103193/1000000)⟩, ⟨78, true, (361743/1000000)⟩, ⟨67, true, (74789/500000)⟩, ⟨56, false, (25039/40000)⟩, ⟨578, true, (202399/1000000)⟩, ⟨457, true, (3039/20000)⟩, ⟨179, true, (127381/1000000)⟩, ⟨478, true, (124137/1000000)⟩, ⟨18, true, (33609/100000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (13151905609/15750250000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (26902141/62750000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 15, 16, 19, 22, 23, 25, 26, 31, 34, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 12, [38, 44, 34, 47, 7, 4, 27], ⟨137, true, (6691/40000)⟩⟩, ⟨.polynomial 13, [11, 22, 1, 45, 30, 44, 14], ⟨789, true, (142629/1000000)⟩⟩, ⟨.polynomial 14, [20, 21, 41, 36, 43, 19, 24], ⟨47, true, (81553/500000)⟩⟩, ⟨.polynomial 40, [21, 34, 9, 47, 44, 17, 27], ⟨157, true, (50693/500000)⟩⟩, ⟨.polynomial 15, [40, 46, 47, 38, 49, 0, 31], ⟨178, true, (147069/1000000)⟩⟩, ⟨.polynomial 17, [48, 34, 25, 17, 26, 15, 29], ⟨567, true, (52407/500000)⟩⟩, ⟨.polynomial 41, [15, 4, 42, 9, 51, 37, 32], ⟨479, true, (21707/200000)⟩⟩, ⟨.polynomial 19, [4, 51, 22], ⟨45, true, (51007/125000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (51007/125000)⟩, ⟨479, true, (21707/200000)⟩, ⟨567, true, (52407/500000)⟩, ⟨178, true, (147069/1000000)⟩, ⟨157, true, (50693/500000)⟩, ⟨47, true, (81553/500000)⟩, ⟨789, true, (142629/1000000)⟩, ⟨137, true, (6691/40000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 21, [52, 20, 2], ⟨56, true, (5428/15625)⟩⟩, ⟨.polynomial 22, [11, 49, 39], ⟨18, true, (67233/200000)⟩⟩, ⟨.polynomial 24, [22, 13, 39], ⟨69, true, (360833/1000000)⟩⟩, ⟨.polynomial 43, [51, 35, 11], ⟨69, false, (637429/1000000)⟩⟩, ⟨.polynomial 44, [27, 46, 8], ⟨145, true, (10823/31250)⟩⟩, ⟨.polynomial 26, [8, 29, 11], ⟨189, true, (417079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [42, 51, 60, 19, 56, 13, 48], ⟨167, true, (12659/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [28, 9, 27, 59, 60, 51, 48], ⟨478, true, (7759/62500)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (7759/62500)⟩, ⟨167, true, (12659/125000)⟩, ⟨189, true, (417079/1000000)⟩, ⟨145, true, (10823/31250)⟩, ⟨69, false, (637429/1000000)⟩, ⟨69, true, (360833/1000000)⟩, ⟨18, true, (67233/200000)⟩, ⟨56, true, (5428/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [42, 30, 27, 60, 57, 48, 2], ⟨179, true, (63693/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [42, 47, 57, 19, 9, 4, 53], ⟨456, true, (102/625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 47, 21, 30, 10, 0, 53], ⟨457, true, (151989/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 48, 22, 31, 62, 20, 39], ⟨578, true, (202407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [28, 30, 60, 32, 63, 0], ⟨568, true, (38909/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [29, 31, 61, 33, 60, 19], ⟨689, true, (146069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [46, 0, 11, 62, 48, 43], ⟨56, false, (125191/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 19, 57, 4, 69, 14, 25], ⟨67, true, (149621/1000000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (149621/1000000)⟩, ⟨56, false, (125191/200000)⟩, ⟨689, true, (146069/1000000)⟩, ⟨568, true, (38909/250000)⟩, ⟨578, true, (202407/1000000)⟩, ⟨457, true, (151989/1000000)⟩, ⟨456, true, (102/625)⟩, ⟨179, true, (63693/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨67, true, (149621/1000000)⟩, ⟨56, false, (125191/200000)⟩, ⟨568, true, (38909/250000)⟩, ⟨578, true, (202407/1000000)⟩, ⟨457, true, (151989/1000000)⟩, ⟨179, true, (63693/500000)⟩, ⟨478, true, (7759/62500)⟩, ⟨167, true, (12659/125000)⟩, ⟨18, true, (67233/200000)⟩, ⟨479, true, (21707/200000)⟩, ⟨178, true, (147069/1000000)⟩, ⟨157, true, (50693/500000)⟩, ⟨789, true, (142629/1000000)⟩, ⟨79, true, (23651/200000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨189, false, (69/100)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 3, 4, 5, 7, 8, 9, 14, 17, 19, 20, 22, 27, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [17, 11, 27, 4, 36, 34, 8], ⟨78, true, (361767/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [18, 12, 28, 5, 27, 3, 24], ⟨678, true, (25799/250000)⟩⟩, ⟨.polynomial 29, [22, 37, 5], ⟨78, false, (18159/31250)⟩⟩, ⟨.polynomial 31, [3, 16, 25], ⟨69, true, (90219/250000)⟩⟩, ⟨.polynomial 1, [22, 35, 0], ⟨689, false, (422619/1000000)⟩⟩, ⟨.polynomial 33, [12, 10, 27], ⟨169, true, (160829/500000)⟩⟩, ⟨.polynomial 34, [16, 11, 18], ⟨189, true, (104271/250000)⟩⟩, ⟨.polynomial 3, [42, 37, 22, 6, 27], ⟨79, true, (59129/500000)⟩⟩]
def state48 : List Endpoint := [⟨79, true, (59129/500000)⟩, ⟨189, true, (104271/250000)⟩, ⟨169, true, (160829/500000)⟩, ⟨689, false, (422619/1000000)⟩, ⟨69, true, (90219/250000)⟩, ⟨78, false, (18159/31250)⟩, ⟨678, true, (25799/250000)⟩, ⟨78, true, (361767/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [39, 2, 4, 31, 3], ⟨16, true, (30039/200000)⟩⟩, ⟨.polynomial 36, [43, 7, 40, 12, 6], ⟨568, true, (77821/500000)⟩⟩, ⟨.polynomial 37, [41, 22, 40, 8, 7], ⟨689, true, (5843/40000)⟩⟩, ⟨.polynomial 13, [9, 26, 0, 46, 33, 45, 12], ⟨789, true, (28527/200000)⟩⟩, ⟨.polynomial 14, [20, 21, 42, 39, 44, 18, 28], ⟨47, true, (163149/1000000)⟩⟩, ⟨.polynomial 40, [21, 37, 6, 48, 45, 16, 31], ⟨157, true, (101399/1000000)⟩⟩, ⟨.polynomial 15, [43, 47, 48, 41, 50, 0, 35], ⟨178, true, (73537/500000)⟩⟩, ⟨.polynomial 17, [49, 37, 29, 15, 30, 13, 33], ⟨567, true, (104819/1000000)⟩⟩]
def state49 : List Endpoint := [⟨567, true, (104819/1000000)⟩, ⟨178, true, (73537/500000)⟩, ⟨157, true, (101399/1000000)⟩, ⟨47, true, (163149/1000000)⟩, ⟨789, true, (28527/200000)⟩, ⟨689, true, (5843/40000)⟩, ⟨568, true, (77821/500000)⟩, ⟨16, true, (30039/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [3, 51, 20], ⟨45, true, (204069/500000)⟩⟩, ⟨.polynomial 21, [52, 17, 1], ⟨56, true, (4343/12500)⟩⟩, ⟨.polynomial 22, [9, 49, 41], ⟨18, true, (67239/200000)⟩⟩, ⟨.polynomial 43, [50, 37, 8], ⟨69, false, (31871/50000)⟩⟩, ⟨.polynomial 44, [24, 47, 6], ⟨145, true, (86597/250000)⟩⟩, ⟨.polynomial 26, [6, 26, 9], ⟨189, true, (83419/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [42, 25, 21, 57, 54, 47, 0], ⟨179, true, (127387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [42, 46, 54, 14, 6, 2, 52], ⟨456, true, (163217/1000000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (163217/1000000)⟩, ⟨179, true, (127387/1000000)⟩, ⟨189, true, (83419/200000)⟩, ⟨145, true, (86597/250000)⟩, ⟨69, false, (31871/50000)⟩, ⟨18, true, (67239/200000)⟩, ⟨56, true, (4343/12500)⟩, ⟨45, true, (204069/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨456, true, (163217/1000000)⟩, ⟨179, true, (127387/1000000)⟩, ⟨69, false, (31871/50000)⟩, ⟨18, true, (67239/200000)⟩, ⟨56, true, (4343/12500)⟩, ⟨45, true, (204069/500000)⟩, ⟨157, true, (101399/1000000)⟩, ⟨789, true, (28527/200000)⟩, ⟨568, true, (77821/500000)⟩, ⟨16, true, (30039/200000)⟩, ⟨79, true, (59129/500000)⟩, ⟨67, true, (149621/1000000)⟩, ⟨167, true, (12659/125000)⟩, ⟨589, true, (10811/100000)⟩, ⟨59, true, (10811/100000)⟩, ⟨145, false, (35847859/62750000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 4, 5, 6, 7, 10, 12, 14, 15, 16, 24, 31, 38, 39, 41, 42, 44, 46, 47, 50, 51, 52, 54, 55, 58, 59, 60, 61] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 18, 10, 11, 5, 0, 22], ⟨457, true, (30401/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 19, 11, 12, 26, 9, 14], ⟨578, true, (20241/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [17, 8, 23, 1, 30, 6, 11], ⟨67, true, (149639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 9, 24, 2, 30, 28, 6], ⟨78, true, (361777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [19, 10, 25, 3, 24, 12, 23], ⟨678, true, (103197/1000000)⟩⟩, ⟨.polynomial 29, [22, 31, 3], ⟨78, false, (116217/200000)⟩⟩, ⟨.polynomial 31, [3, 16, 24], ⟨69, true, (360897/1000000)⟩⟩, ⟨.polynomial 1, [23, 31, 0], ⟨689, false, (211299/500000)⟩⟩]
def state51 : List Endpoint := [⟨689, false, (211299/500000)⟩, ⟨69, true, (360897/1000000)⟩, ⟨78, false, (116217/200000)⟩, ⟨678, true, (103197/1000000)⟩, ⟨78, true, (361777/1000000)⟩, ⟨67, true, (149639/1000000)⟩, ⟨578, true, (20241/100000)⟩, ⟨457, true, (30401/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 33, [20, 9, 26], ⟨169, true, (321659/1000000)⟩⟩, ⟨.polynomial 3, [35, 32, 23, 5, 26], ⟨79, true, (118259/1000000)⟩⟩, ⟨.polynomial 35, [34, 1, 3, 29, 2], ⟨16, true, (2347/15625)⟩⟩, ⟨.polynomial 36, [36, 6, 35, 9, 5], ⟨568, true, (38911/250000)⟩⟩, ⟨.polynomial 37, [36, 19, 35, 7, 6], ⟨689, true, (73039/500000)⟩⟩, ⟨.polynomial 22, [2, 37, 32], ⟨18, true, (21013/62500)⟩⟩, ⟨.polynomial 24, [11, 4, 32], ⟨69, true, (180449/500000)⟩⟩, ⟨.polynomial 43, [39, 31, 2], ⟨69, false, (637417/1000000)⟩⟩]
def state52 : List Endpoint := [⟨69, false, (637417/1000000)⟩, ⟨69, true, (180449/500000)⟩, ⟨18, true, (21013/62500)⟩, ⟨689, true, (73039/500000)⟩, ⟨568, true, (38911/250000)⟩, ⟨16, true, (2347/15625)⟩, ⟨79, true, (118259/1000000)⟩, ⟨169, true, (321659/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨69, false, (637417/1000000)⟩, ⟨69, true, (180449/500000)⟩, ⟨18, true, (21013/62500)⟩, ⟨568, true, (38911/250000)⟩, ⟨79, true, (118259/1000000)⟩, ⟨67, true, (149639/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 6, 13, 29, 34, 35, 37, 40, 41] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [0, 7, 4, 5, 11, 3, 6], ⟨578, true, (202411/1000000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (202411/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-21013/62500),[])]
def factor1 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-180449/500000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-118259/1000000),[])]
def factor5 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-202411/1000000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (21013/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((21013/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (180449/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((180449/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (118259/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((118259/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (202411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((202411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(540287/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((459713/1000000),(220/251)), ((354457/1000000),(220/251)), ((1571/8000),(133801/200000)), ((191859/1000000),(712131/1000000)), ((21103/40000),(220/251)), ((79179/100000),1), ((31/251),(553493/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(540287/1000000)⟩, ⟨0,5,true,(459713/1000000)⟩, ⟨1,9,true,(21103/40000)⟩, ⟨2,7,true,(1571/8000)⟩, ⟨3,6,true,(354457/1000000)⟩, ⟨4,8,true,(191859/1000000)⟩, ⟨5,8,false,(712131/1000000)⟩, ⟨6,7,false,(133801/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRpmmmm
