module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the RE/HA route rmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmmm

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

open UpperSigns.RE_HA (base)

def facts : List SFact := [Bracket.fact (5,7,8) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,6) false, Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht0 (by rfl)
  let tb11 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,9,2) true) :: tb8
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf11 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    exact p.entry_cap_outside (k := 1) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb12 := (Bracket.fact (2,4,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb14 := (Bracket.fact (8,9,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (9,2,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (4,0,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb16 := (Bracket.fact (2,4,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,5,6) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyTrace_sound (steps := [(⟨2,0,4,5,6⟩, Bracket.fact (2,5,6) false), (⟨5,0,3,7,8⟩, Bracket.fact (5,7,8) true)]) ht16 (by decide +kernel)
  exact ht18

def seeds : List Endpoint := [⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [[(1,[46, 78]), (-1,[47, 68]), (-1,[48, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(1,[34, 146]), (-1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(1,[34, 468]), (-1,[46, 348]), (-1,[48, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(-1,[46, 678]), (-1,[67, 468]), (1,[68, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (1,[68, 478]), (-1,[78, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 1 7 0 3 4 6
def clause : Clause := [[(-1,[34, 167]), (-1,[346, 17]), (-1,[46, 137]), (1,[36, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (0,1,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(-1,[12, 136]), (1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 0 2 3 4
def clause : Clause := [[(-1,[23, 468]), (-1,[234, 68]), (1,[34, 268]), (-1,[24, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 7 0 2 4 8
def clause : Clause := [[(-1,[24, 678]), (-1,[248, 67]), (1,[48, 267]), (-1,[28, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 48, 26], ⟨36, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [9, 41, 17], ⟨46, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [10, 50, 18], ⟨68, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [11, 50, 42], ⟨478, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [5, 30, 27], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [61, 54, 58, 57, 16], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [62, 52, 61, 57, 16], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 6, [60, 53, 0, 56, 18], ⟨18, true, (10807/100000)⟩⟩]
def state0 : List Endpoint := [⟨18, true, (10807/100000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨478, false, (566989/1000000)⟩, ⟨68, false, (380989/1000000)⟩, ⟨46, false, (566989/1000000)⟩, ⟨36, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [58, 0, 54, 53, 15], ⟨14, true, (46723/500000)⟩⟩, ⟨.polynomial 8, [56, 49, 55, 50, 7], ⟨78, true, (129087/1000000)⟩⟩, ⟨.polynomial 9, [62, 33, 4, 36, 11], ⟨36, true, (58041/250000)⟩⟩, ⟨.polynomial 10, [2, 37, 59, 38, 21], ⟨146, true, (48209/200000)⟩⟩, ⟨.polynomial 11, [60, 37, 58, 38, 22], ⟨468, true, (107811/1000000)⟩⟩, ⟨.polynomial 12, [61, 25, 54, 0, 10], ⟨467, true, (94421/1000000)⟩⟩, ⟨.polynomial 13, [49, 37, 45, 40, 9], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [8, 40, 61, 53, 17], ⟨38, true, (14123/125000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (14123/125000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨467, true, (94421/1000000)⟩, ⟨468, true, (107811/1000000)⟩, ⟨146, true, (48209/200000)⟩, ⟨36, true, (58041/250000)⟩, ⟨78, true, (129087/1000000)⟩, ⟨14, true, (46723/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [62, 28, 6, 3, 12], ⟨68, true, (69189/500000)⟩⟩, ⟨.polynomial 16, [69, 30, 43, 59, 65, 39, 16], ⟨147, true, (212137/1000000)⟩⟩, ⟨.polynomial 17, [70, 30, 43, 59, 2, 4, 26], ⟨367, true, (13921/125000)⟩⟩, ⟨.polynomial 18, [65, 26, 19], ⟨45, false, (168471/250000)⟩⟩, ⟨.polynomial 19, [67, 61, 6], ⟨46, true, (280421/1000000)⟩⟩, ⟨.polynomial 20, [29, 4, 8], ⟨46, false, (1267/2500)⟩⟩, ⟨.polynomial 21, [7, 57, 48], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 22, [24, 49, 11], ⟨136, false, (10849/20000)⟩⟩]
def state2 : List Endpoint := [⟨136, false, (10849/20000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨46, false, (1267/2500)⟩, ⟨46, true, (280421/1000000)⟩, ⟨45, false, (168471/250000)⟩, ⟨367, true, (13921/125000)⟩, ⟨147, true, (212137/1000000)⟩, ⟨68, true, (69189/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [50, 5, 10], ⟨347, true, (298789/1000000)⟩⟩, ⟨.polynomial 24, [47, 6, 38], ⟨136, true, (37171/125000)⟩⟩, ⟨.polynomial 25, [12, 13, 38], ⟨478, true, (4613/15625)⟩⟩, ⟨.polynomial 26, [70, 3], ⟨13, true, (131059/1000000)⟩⟩, ⟨.polynomial 27, [71, 6], ⟨14, true, (140781/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [57], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [41, 57, 10, 20, 41], ⟨36, false, (465909/1000000)⟩⟩]
def state3 : List Endpoint := [⟨36, false, (465909/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨14, true, (140781/1000000)⟩, ⟨13, true, (131059/1000000)⟩, ⟨478, true, (4613/15625)⟩, ⟨136, true, (37171/125000)⟩, ⟨347, true, (298789/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 2,5, false⟩, [42, 58, 11, 21, 86, 38, 36], ⟨256, false, (63433/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [43, 59, 12, 22, 86, 38, 36], ⟨126, false, (348369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [44, 60, 13, 23, 6, 35], ⟨136, false, (472017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [45, 61, 14, 24, 6, 62], ⟨146, true, (49493/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [46, 62, 15, 25, 82, 61], ⟨468, true, (1687/15625)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [15, 23, 78, 84, 83, 20], ⟨78, true, (19093/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [46, 1, 21, 17, 46], ⟨68, false, (1823/5000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [47, 12, 1, 86, 95, 16, 77], ⟨237, true, (13273/100000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (13273/100000)⟩, ⟨68, false, (1823/5000)⟩, ⟨78, true, (19093/125000)⟩, ⟨468, true, (1687/15625)⟩, ⟨146, true, (49493/200000)⟩, ⟨136, false, (472017/1000000)⟩, ⟨126, false, (348369/500000)⟩, ⟨256, false, (63433/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [48, 13, 2, 87, 48], ⟨478, false, (101449/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [8, 55, 70, 73, 94, 86, 84], ⟨17, true, (120269/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 55, 71, 72, 79, 62, 61], ⟨457, true, (121899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [44, 7, 17, 69, 95, 15], ⟨36, true, (249359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [45, 8, 18, 70, 54, 15], ⟨46, false, (450577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [46, 9, 19, 71, 54, 25, 90], ⟨56, false, (704887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [47, 10, 20, 72, 52, 50, 79], ⟨256, false, (156267/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 29, 69, 22, 103, 102, 100], ⟨27, true, (22547/200000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (22547/200000)⟩, ⟨256, false, (156267/250000)⟩, ⟨56, false, (704887/1000000)⟩, ⟨46, false, (450577/1000000)⟩, ⟨36, true, (249359/1000000)⟩, ⟨457, true, (121899/1000000)⟩, ⟨17, true, (120269/1000000)⟩, ⟨478, false, (101449/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨27, true, (22547/200000)⟩, ⟨256, false, (156267/250000)⟩, ⟨56, false, (704887/1000000)⟩, ⟨46, false, (450577/1000000)⟩, ⟨36, true, (249359/1000000)⟩, ⟨457, true, (121899/1000000)⟩, ⟨17, true, (120269/1000000)⟩, ⟨478, false, (101449/200000)⟩, ⟨237, true, (13273/100000)⟩, ⟨68, false, (1823/5000)⟩, ⟨78, true, (19093/125000)⟩, ⟨468, true, (1687/15625)⟩, ⟨136, false, (472017/1000000)⟩, ⟨126, false, (348369/500000)⟩, ⟨36, false, (465909/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨136, true, (37171/125000)⟩, ⟨347, true, (298789/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨46, true, (280421/1000000)⟩, ⟨45, false, (168471/250000)⟩, ⟨147, true, (212137/1000000)⟩, ⟨38, true, (14123/125000)⟩, ⟨467, true, (94421/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 22, 23, 25, 27, 28, 30, 32, 34, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 86, 89, 92, 94, 95, 100, 101, 104] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [25, 22, 44, 18, 16, 55], ⟨127, true, (22989/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [8, 36, 12, 25, 60, 11], ⟨68, true, (19969/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [9, 37, 13, 26, 21, 10, 58], ⟨236, true, (68683/500000)⟩⟩, ⟨.polynomial 30, [3, 63, 56], ⟨24, true, (59747/200000)⟩⟩, ⟨.polynomial 31, [10, 61, 40], ⟨16, true, (306269/1000000)⟩⟩, ⟨.polynomial 32, [2, 59, 52], ⟨234, true, (161683/500000)⟩⟩, ⟨.polynomial 33, [59, 57, 11], ⟨245, true, (307899/1000000)⟩⟩, ⟨.polynomial 34, [6, 57, 43], ⟨126, true, (60189/200000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (60189/200000)⟩, ⟨245, true, (307899/1000000)⟩, ⟨234, true, (161683/500000)⟩, ⟨16, true, (306269/1000000)⟩, ⟨24, true, (59747/200000)⟩, ⟨236, true, (68683/500000)⟩, ⟨68, true, (19969/125000)⟩, ⟨127, true, (22989/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [71, 67, 4, 31, 42], ⟨28, true, (11711/100000)⟩⟩, ⟨.polynomial 8, [69, 7, 68, 66, 12], ⟨78, true, (22027/125000)⟩⟩, ⟨.polynomial 35, [4, 27, 26, 57, 35], ⟨236, true, (70179/500000)⟩⟩, ⟨.polynomial 36, [60, 49, 56, 51, 26], ⟨359, true, (6661/40000)⟩⟩, ⟨.polynomial 37, [74, 29, 7, 28, 25], ⟨13, true, (166669/1000000)⟩⟩, ⟨.polynomial 38, [29, 49, 5, 57, 25], ⟨127, true, (116207/1000000)⟩⟩, ⟨.polynomial 12, [34, 49, 71, 25, 23], ⟨467, true, (99067/1000000)⟩⟩, ⟨.polynomial 14, [6, 61, 74, 71, 41], ⟨38, true, (57147/500000)⟩⟩]
def state7 : List Endpoint := [⟨38, true, (57147/500000)⟩, ⟨467, true, (99067/1000000)⟩, ⟨127, true, (116207/1000000)⟩, ⟨13, true, (166669/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨236, true, (70179/500000)⟩, ⟨78, true, (22027/125000)⟩, ⟨28, true, (11711/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [75, 51, 6, 27, 23], ⟨68, true, (41187/250000)⟩⟩, ⟨.polynomial 16, [78, 53, 64, 23, 37, 61, 31], ⟨147, true, (21851/100000)⟩⟩, ⟨.polynomial 17, [79, 53, 64, 75, 2, 3, 50], ⟨367, true, (112237/1000000)⟩⟩, ⟨.polynomial 19, [79, 76, 4], ⟨46, true, (285067/1000000)⟩⟩, ⟨.polynomial 21, [9, 74, 67], ⟨234, true, (163179/500000)⟩⟩, ⟨.polynomial 39, [74, 7, 3], ⟨124, true, (427717/1000000)⟩⟩, ⟨.polynomial 23, [69, 3, 7], ⟨347, true, (19019/62500)⟩⟩, ⟨.polynomial 24, [67, 4, 59], ⟨136, true, (298237/1000000)⟩⟩]
def state8 : List Endpoint := [⟨136, true, (298237/1000000)⟩, ⟨347, true, (19019/62500)⟩, ⟨124, true, (427717/1000000)⟩, ⟨234, true, (163179/500000)⟩, ⟨46, true, (285067/1000000)⟩, ⟨367, true, (112237/1000000)⟩, ⟨147, true, (21851/100000)⟩, ⟨68, true, (41187/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [9, 35, 59], ⟨478, true, (60007/200000)⟩⟩, ⟨.polynomial 27, [20, 28], ⟨14, true, (171373/1000000)⟩⟩, ⟨.polynomial 40, [21, 28], ⟨15, true, (95237/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨123, true, (163179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [62, 75, 8, 32, 62], ⟨36, false, (461263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [63, 76, 9, 33, 91, 58, 56], ⟨126, false, (695539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [64, 77, 10, 34, 17, 55], ⟨136, false, (23161/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [65, 78, 11, 35, 5, 79], ⟨146, true, (31837/125000)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (31837/125000)⟩, ⟨136, false, (23161/50000)⟩, ⟨126, false, (695539/1000000)⟩, ⟨36, false, (461263/1000000)⟩, ⟨123, true, (163179/500000)⟩, ⟨15, true, (95237/1000000)⟩, ⟨14, true, (171373/1000000)⟩, ⟨478, true, (60007/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, true, (31837/125000)⟩, ⟨136, false, (23161/50000)⟩, ⟨126, false, (695539/1000000)⟩, ⟨36, false, (461263/1000000)⟩, ⟨123, true, (163179/500000)⟩, ⟨15, true, (95237/1000000)⟩, ⟨14, true, (171373/1000000)⟩, ⟨478, true, (60007/200000)⟩, ⟨136, true, (298237/1000000)⟩, ⟨347, true, (19019/62500)⟩, ⟨124, true, (427717/1000000)⟩, ⟨234, true, (163179/500000)⟩, ⟨46, true, (285067/1000000)⟩, ⟨147, true, (21851/100000)⟩, ⟨68, true, (41187/250000)⟩, ⟨38, true, (57147/500000)⟩, ⟨467, true, (99067/1000000)⟩, ⟨127, true, (116207/1000000)⟩, ⟨13, true, (166669/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨236, true, (70179/500000)⟩, ⟨245, true, (307899/1000000)⟩, ⟨16, true, (306269/1000000)⟩, ⟨24, true, (59747/200000)⟩, ⟨256, false, (156267/250000)⟩, ⟨46, false, (450577/1000000)⟩, ⟨36, true, (249359/1000000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 28, 33, 35, 36, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [37, 49, 12, 26, 59, 48], ⟨468, true, (108483/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [26, 17, 58, 61, 60, 15], ⟨78, true, (177247/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [27, 18, 59, 62, 65, 13, 22], ⟨237, true, (7547/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [38, 2, 17, 15, 38], ⟨68, false, (359439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [39, 11, 2, 64, 39], ⟨478, false, (241371/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [29, 45, 56, 57, 67, 10, 27], ⟨17, true, (125063/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 45, 57, 23, 27, 51, 50], ⟨457, true, (31453/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [35, 7, 15, 56, 68, 25], ⟨36, true, (10153/40000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (10153/40000)⟩, ⟨457, true, (31453/250000)⟩, ⟨17, true, (125063/1000000)⟩, ⟨478, false, (241371/500000)⟩, ⟨68, false, (359439/1000000)⟩, ⟨237, true, (7547/50000)⟩, ⟨78, true, (177247/1000000)⟩, ⟨468, true, (108483/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [36, 8, 16, 57, 45, 14], ⟨46, false, (446499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [37, 9, 17, 58, 45, 36, 14], ⟨56, false, (704449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [38, 10, 18, 59, 43, 41, 63], ⟨256, false, (125001/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [39, 24, 58, 20, 74, 34, 73], ⟨27, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 25, 59, 21, 16, 22], ⟨127, true, (126743/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [8, 51, 12, 29, 72, 11], ⟨68, true, (17353/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [9, 52, 13, 30, 25, 11, 70], ⟨236, true, (2359/15625)⟩⟩, ⟨.polynomial 30, [3, 75, 69], ⟨24, true, (300829/1000000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (300829/1000000)⟩, ⟨236, true, (2359/15625)⟩, ⟨68, true, (17353/100000)⟩, ⟨127, true, (126743/1000000)⟩, ⟨27, true, (114829/1000000)⟩, ⟨256, false, (125001/200000)⟩, ⟨56, false, (704449/1000000)⟩, ⟨46, false, (446499/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [10, 73, 55], ⟨16, true, (311063/1000000)⟩⟩, ⟨.polynomial 32, [2, 72, 66], ⟨234, true, (21061/62500)⟩⟩, ⟨.polynomial 33, [72, 70, 11], ⟨245, true, (77953/250000)⟩⟩, ⟨.polynomial 34, [6, 70, 58], ⟨126, true, (312743/1000000)⟩⟩, ⟨.polynomial 5, [83, 79, 4, 35, 57], ⟨28, true, (117861/1000000)⟩⟩, ⟨.polynomial 8, [81, 7, 80, 78, 12], ⟨78, true, (36139/200000)⟩⟩, ⟨.polynomial 37, [84, 30, 5, 26, 24], ⟨13, true, (23229/125000)⟩⟩, ⟨.polynomial 38, [27, 62, 3, 70, 24], ⟨127, true, (128311/1000000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (128311/1000000)⟩, ⟨13, true, (23229/125000)⟩, ⟨78, true, (36139/200000)⟩, ⟨28, true, (117861/1000000)⟩, ⟨126, true, (312743/1000000)⟩, ⟨245, true, (77953/250000)⟩, ⟨234, true, (21061/62500)⟩, ⟨16, true, (311063/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨127, true, (128311/1000000)⟩, ⟨13, true, (23229/125000)⟩, ⟨78, true, (36139/200000)⟩, ⟨28, true, (117861/1000000)⟩, ⟨245, true, (77953/250000)⟩, ⟨234, true, (21061/62500)⟩, ⟨16, true, (311063/1000000)⟩, ⟨24, true, (300829/1000000)⟩, ⟨236, true, (2359/15625)⟩, ⟨256, false, (125001/200000)⟩, ⟨56, false, (704449/1000000)⟩, ⟨46, false, (446499/1000000)⟩, ⟨36, true, (10153/40000)⟩, ⟨17, true, (125063/1000000)⟩, ⟨478, false, (241371/500000)⟩, ⟨68, false, (359439/1000000)⟩, ⟨468, true, (108483/1000000)⟩, ⟨36, false, (461263/1000000)⟩, ⟨46, true, (285067/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 19, 20, 23, 27, 36, 43, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [18, 30, 49, 16, 15], ⟨467, true, (4073/40000)⟩⟩, ⟨.polynomial 14, [4, 41, 52, 49, 23], ⟨38, true, (143/1250)⟩⟩, ⟨.polynomial 15, [53, 32, 4, 18, 16], ⟨68, true, (5447/31250)⟩⟩, ⟨.polynomial 16, [56, 34, 44, 16, 21, 42, 20], ⟨147, true, (44523/200000)⟩⟩, ⟨.polynomial 17, [57, 34, 44, 53, 2, 3, 32], ⟨367, true, (11267/100000)⟩⟩, ⟨.polynomial 19, [57, 54, 4], ⟨46, true, (11513/40000)⟩⟩, ⟨.polynomial 39, [52, 6, 2], ⟨124, true, (221963/500000)⟩⟩, ⟨.polynomial 23, [48, 2, 6], ⟨347, true, (61499/200000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (61499/200000)⟩, ⟨124, true, (221963/500000)⟩, ⟨46, true, (11513/40000)⟩, ⟨367, true, (11267/100000)⟩, ⟨147, true, (44523/200000)⟩, ⟨68, true, (5447/31250)⟩, ⟨38, true, (143/1250)⟩, ⟨467, true, (4073/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [47, 3, 39], ⟨136, true, (29867/100000)⟩⟩, ⟨.polynomial 25, [8, 25, 39], ⟨478, true, (75827/250000)⟩⟩, ⟨.polynomial 27, [16, 21], ⟨14, true, (2739/15625)⟩⟩, ⟨.polynomial 40, [17, 21], ⟨15, true, (96861/1000000)⟩⟩, ⟨.polynomial 28, [17], ⟨123, true, (21061/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [42, 54, 7, 25, 42], ⟨36, false, (91701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [43, 55, 8, 26, 68, 39, 37], ⟨126, false, (173707/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [44, 56, 9, 27, 4, 57], ⟨146, true, (257411/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (257411/1000000)⟩, ⟨126, false, (173707/250000)⟩, ⟨36, false, (91701/200000)⟩, ⟨123, true, (21061/62500)⟩, ⟨15, true, (96861/1000000)⟩, ⟨14, true, (2739/15625)⟩, ⟨478, true, (75827/250000)⟩, ⟨136, true, (29867/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [45, 57, 10, 28, 67, 56], ⟨468, true, (27197/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [28, 16, 66, 69, 68, 14], ⟨78, true, (22607/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [29, 17, 67, 70, 73, 23, 26], ⟨237, true, (38973/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [47, 2, 16, 13, 39, 46], ⟨56, false, (351481/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [48, 3, 17, 14, 48], ⟨68, false, (44547/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [49, 11, 3, 73, 49], ⟨478, false, (479133/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [31, 54, 65, 66, 76, 10, 28], ⟨17, true, (63011/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 54, 66, 23, 27, 60, 59], ⟨457, true, (12637/100000)⟩⟩]
def state15 : List Endpoint := [⟨457, true, (12637/100000)⟩, ⟨17, true, (63011/500000)⟩, ⟨478, false, (479133/1000000)⟩, ⟨68, false, (44547/125000)⟩, ⟨56, false, (351481/500000)⟩, ⟨237, true, (38973/250000)⟩, ⟨78, true, (22607/125000)⟩, ⟨468, true, (27197/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 8, 15, 65, 77, 25], ⟨36, true, (256201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [46, 9, 16, 66, 54, 14], ⟨46, false, (111417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [47, 10, 17, 67, 52, 50, 71], ⟨256, false, (312487/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 23, 66, 19, 82, 34, 81], ⟨27, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 24, 67, 20, 15, 21], ⟨127, true, (8293/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [7, 59, 12, 28, 80, 11], ⟨68, true, (175769/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [8, 60, 13, 29, 35, 11, 78], ⟨236, true, (30927/200000)⟩⟩, ⟨.polynomial 30, [3, 83, 77], ⟨24, true, (301051/1000000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (301051/1000000)⟩, ⟨236, true, (30927/200000)⟩, ⟨68, true, (175769/1000000)⟩, ⟨127, true, (8293/62500)⟩, ⟨27, true, (115051/1000000)⟩, ⟨256, false, (312487/500000)⟩, ⟨46, false, (111417/250000)⟩, ⟨36, true, (256201/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [9, 81, 63], ⟨16, true, (156011/500000)⟩⟩, ⟨.polynomial 32, [2, 80, 74], ⟨234, true, (68127/200000)⟩⟩, ⟨.polynomial 33, [80, 78, 10], ⟨245, true, (31237/100000)⟩⟩, ⟨.polynomial 41, [81, 6, 31], ⟨124, true, (448303/1000000)⟩⟩, ⟨.polynomial 5, [91, 87, 4, 34, 65], ⟨28, true, (11793/100000)⟩⟩, ⟨.polynomial 8, [89, 7, 88, 86, 11], ⟨78, true, (181499/1000000)⟩⟩, ⟨.polynomial 37, [92, 29, 5, 25, 23], ⟨13, true, (191299/1000000)⟩⟩, ⟨.polynomial 42, [26, 35, 3, 78, 60], ⟨127, true, (133153/1000000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (133153/1000000)⟩, ⟨13, true, (191299/1000000)⟩, ⟨78, true, (181499/1000000)⟩, ⟨28, true, (11793/100000)⟩, ⟨124, true, (448303/1000000)⟩, ⟨245, true, (31237/100000)⟩, ⟨234, true, (68127/200000)⟩, ⟨16, true, (156011/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨127, true, (133153/1000000)⟩, ⟨13, true, (191299/1000000)⟩, ⟨78, true, (181499/1000000)⟩, ⟨28, true, (11793/100000)⟩, ⟨245, true, (31237/100000)⟩, ⟨234, true, (68127/200000)⟩, ⟨16, true, (156011/500000)⟩, ⟨24, true, (301051/1000000)⟩, ⟨236, true, (30927/200000)⟩, ⟨256, false, (312487/500000)⟩, ⟨46, false, (111417/250000)⟩, ⟨36, true, (256201/1000000)⟩, ⟨17, true, (63011/500000)⟩, ⟨478, false, (479133/1000000)⟩, ⟨68, false, (44547/125000)⟩, ⟨56, false, (351481/500000)⟩, ⟨468, true, (27197/250000)⟩, ⟨36, false, (91701/200000)⟩, ⟨46, true, (11513/40000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 19, 20, 23, 26, 34, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 12, [18, 30, 49, 16, 14], ⟨467, true, (207/2000)⟩⟩, ⟨.polynomial 14, [4, 41, 52, 49, 23], ⟨38, true, (11441/100000)⟩⟩, ⟨.polynomial 15, [53, 32, 4, 18, 15], ⟨68, true, (35183/200000)⟩⟩, ⟨.polynomial 16, [56, 34, 44, 15, 21, 42, 20], ⟨147, true, (56177/250000)⟩⟩, ⟨.polynomial 17, [57, 34, 44, 53, 2, 3, 32], ⟨367, true, (56463/500000)⟩⟩, ⟨.polynomial 19, [57, 54, 4], ⟨46, true, (579/2000)⟩⟩, ⟨.polynomial 39, [52, 6, 2], ⟨124, true, (450861/1000000)⟩⟩, ⟨.polynomial 23, [48, 2, 6], ⟨347, true, (154713/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (154713/500000)⟩, ⟨124, true, (450861/1000000)⟩, ⟨46, true, (579/2000)⟩, ⟨367, true, (56463/500000)⟩, ⟨147, true, (56177/250000)⟩, ⟨68, true, (35183/200000)⟩, ⟨38, true, (11441/100000)⟩, ⟨467, true, (207/2000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [47, 3, 39], ⟨136, true, (149463/500000)⟩⟩, ⟨.polynomial 25, [8, 25, 39], ⟨478, true, (38161/125000)⟩⟩, ⟨.polynomial 27, [16, 20], ⟨14, true, (17609/100000)⟩⟩, ⟨.polynomial 40, [17, 26], ⟨15, true, (97613/1000000)⟩⟩, ⟨.polynomial 28, [17], ⟨123, true, (68127/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [42, 54, 7, 24, 42], ⟨36, false, (45683/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [43, 55, 8, 25, 68, 39, 37], ⟨126, false, (173599/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [44, 56, 9, 26, 4, 57], ⟨146, true, (64721/250000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (64721/250000)⟩, ⟨126, false, (173599/250000)⟩, ⟨36, false, (45683/100000)⟩, ⟨123, true, (68127/200000)⟩, ⟨15, true, (97613/1000000)⟩, ⟨14, true, (17609/100000)⟩, ⟨478, true, (38161/125000)⟩, ⟨136, true, (149463/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [45, 57, 10, 27, 67, 56], ⟨468, true, (54487/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [27, 16, 66, 69, 68, 14], ⟨78, true, (181529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [28, 17, 67, 70, 73, 23, 26], ⟨237, true, (157537/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [47, 2, 16, 13, 39, 46], ⟨56, false, (87789/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [48, 3, 17, 14, 48], ⟨68, false, (70903/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [49, 11, 3, 73, 49], ⟨478, false, (23923/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [31, 54, 65, 66, 76, 10, 28], ⟨17, true, (63139/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 54, 66, 23, 27, 60, 59], ⟨457, true, (25293/200000)⟩⟩]
def state20 : List Endpoint := [⟨457, true, (25293/200000)⟩, ⟨17, true, (63139/500000)⟩, ⟨478, false, (23923/50000)⟩, ⟨68, false, (70903/200000)⟩, ⟨56, false, (87789/125000)⟩, ⟨237, true, (157537/1000000)⟩, ⟨78, true, (181529/1000000)⟩, ⟨468, true, (54487/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 8, 15, 65, 77, 25], ⟨36, true, (32123/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [46, 9, 16, 66, 54, 14], ⟨46, false, (222669/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [47, 10, 17, 67, 52, 50, 71], ⟨256, false, (156239/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 23, 66, 19, 82, 34, 81], ⟨27, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 24, 67, 20, 15, 21], ⟨127, true, (135167/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [7, 59, 12, 28, 80, 11], ⟨68, true, (2203/12500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [8, 60, 13, 29, 35, 11, 78], ⟨236, true, (19479/125000)⟩⟩, ⟨.polynomial 30, [3, 83, 77], ⟨24, true, (12043/40000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (12043/40000)⟩, ⟨236, true, (19479/125000)⟩, ⟨68, true, (2203/12500)⟩, ⟨127, true, (135167/1000000)⟩, ⟨27, true, (4603/40000)⟩, ⟨256, false, (156239/250000)⟩, ⟨46, false, (222669/500000)⟩, ⟨36, true, (32123/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [9, 81, 63], ⟨16, true, (156139/500000)⟩⟩, ⟨.polynomial 32, [2, 80, 74], ⟨234, true, (42729/125000)⟩⟩, ⟨.polynomial 33, [80, 78, 10], ⟨245, true, (62493/200000)⟩⟩, ⟨.polynomial 41, [81, 6, 31], ⟨124, true, (3623/8000)⟩⟩, ⟨.polynomial 8, [88, 6, 87, 85, 10], ⟨78, true, (45433/250000)⟩⟩, ⟨.polynomial 37, [91, 28, 4, 24, 22], ⟨13, true, (96611/500000)⟩⟩, ⟨.polynomial 42, [25, 34, 2, 77, 59], ⟨127, true, (135381/1000000)⟩⟩, ⟨.polynomial 12, [33, 69, 88, 22, 18], ⟨467, true, (104531/1000000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (104531/1000000)⟩, ⟨127, true, (135381/1000000)⟩, ⟨13, true, (96611/500000)⟩, ⟨78, true, (45433/250000)⟩, ⟨124, true, (3623/8000)⟩, ⟨245, true, (62493/200000)⟩, ⟨234, true, (42729/125000)⟩, ⟨16, true, (156139/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨467, true, (104531/1000000)⟩, ⟨127, true, (135381/1000000)⟩, ⟨13, true, (96611/500000)⟩, ⟨78, true, (45433/250000)⟩, ⟨245, true, (62493/200000)⟩, ⟨234, true, (42729/125000)⟩, ⟨16, true, (156139/500000)⟩, ⟨24, true, (12043/40000)⟩, ⟨236, true, (19479/125000)⟩, ⟨256, false, (156239/250000)⟩, ⟨46, false, (222669/500000)⟩, ⟨36, true, (32123/125000)⟩, ⟨17, true, (63139/500000)⟩, ⟨478, false, (23923/50000)⟩, ⟨56, false, (87789/125000)⟩, ⟨468, true, (54487/500000)⟩, ⟨36, false, (45683/100000)⟩, ⟨46, true, (579/2000)⟩, ⟨38, true, (11441/100000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 20, 23, 26, 34, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [51, 30, 3, 15, 13], ⟨68, true, (88143/500000)⟩⟩, ⟨.polynomial 16, [54, 32, 42, 13, 18, 40, 17], ⟨147, true, (9037/40000)⟩⟩, ⟨.polynomial 17, [55, 32, 42, 51, 20, 2, 30], ⟨367, true, (113083/1000000)⟩⟩, ⟨.polynomial 43, [58, 18, 8, 2, 10, 41, 32], ⟨268, true, (11723/100000)⟩⟩, ⟨.polynomial 19, [56, 53, 4], ⟨46, true, (290531/1000000)⟩⟩, ⟨.polynomial 39, [51, 6, 3], ⟨124, true, (227153/500000)⟩⟩, ⟨.polynomial 23, [47, 3, 6], ⟨347, true, (155307/500000)⟩⟩, ⟨.polynomial 24, [46, 4, 38], ⟨136, true, (299083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (299083/1000000)⟩, ⟨347, true, (155307/500000)⟩, ⟨124, true, (227153/500000)⟩, ⟨46, true, (290531/1000000)⟩, ⟨268, true, (11723/100000)⟩, ⟨367, true, (113083/1000000)⟩, ⟨147, true, (9037/40000)⟩, ⟨68, true, (88143/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [8, 23, 38], ⟨478, true, (61301/200000)⟩⟩, ⟨.polynomial 27, [15, 19], ⟨14, true, (35267/200000)⟩⟩, ⟨.polynomial 40, [16, 24], ⟨15, true, (24473/250000)⟩⟩, ⟨.polynomial 28, [16], ⟨123, true, (42729/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [41, 53, 7, 23, 41], ⟨36, false, (455799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [42, 54, 8, 24, 67, 38, 36], ⟨126, false, (69413/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [43, 55, 9, 25, 4, 56], ⟨146, true, (64941/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [44, 56, 10, 26, 66, 55], ⟨468, true, (3409/31250)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (3409/31250)⟩, ⟨146, true, (64941/250000)⟩, ⟨126, false, (69413/100000)⟩, ⟨36, false, (455799/1000000)⟩, ⟨123, true, (42729/125000)⟩, ⟨15, true, (24473/250000)⟩, ⟨14, true, (35267/200000)⟩, ⟨478, true, (61301/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [26, 16, 65, 68, 67, 15], ⟨78, true, (181741/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [27, 17, 66, 69, 72, 22, 25], ⟨237, true, (39521/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [46, 2, 17, 13, 38, 45], ⟨56, false, (2194/3125)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [47, 3, 18, 14, 47], ⟨68, false, (35337/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [48, 11, 3, 72, 48], ⟨478, false, (59781/125000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [30, 53, 64, 65, 75, 10, 27], ⟨17, true, (63179/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 53, 65, 23, 26, 59, 58], ⟨457, true, (126491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [44, 8, 15, 64, 76, 25], ⟨36, true, (8041/31250)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (8041/31250)⟩, ⟨457, true, (126491/1000000)⟩, ⟨17, true, (63179/500000)⟩, ⟨478, false, (59781/125000)⟩, ⟨68, false, (35337/100000)⟩, ⟨56, false, (2194/3125)⟩, ⟨237, true, (39521/250000)⟩, ⟨78, true, (181741/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [45, 9, 16, 65, 53, 14], ⟨46, false, (222581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [46, 10, 17, 66, 51, 49, 70], ⟨256, false, (39059/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [47, 24, 65, 19, 81, 33, 80], ⟨27, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 25, 66, 20, 15, 21], ⟨127, true, (68157/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [7, 58, 12, 28, 79, 11], ⟨68, true, (17641/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [8, 59, 13, 29, 34, 11, 77], ⟨236, true, (156233/1000000)⟩⟩, ⟨.polynomial 30, [3, 82, 76], ⟨24, true, (301077/1000000)⟩⟩, ⟨.polynomial 31, [9, 80, 62], ⟨16, true, (156179/500000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (156179/500000)⟩, ⟨24, true, (301077/1000000)⟩, ⟨236, true, (156233/1000000)⟩, ⟨68, true, (17641/100000)⟩, ⟨127, true, (68157/500000)⟩, ⟨27, true, (115077/1000000)⟩, ⟨256, false, (39059/62500)⟩, ⟨46, false, (222581/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [2, 79, 73], ⟨234, true, (342233/1000000)⟩⟩, ⟨.polynomial 33, [79, 77, 10], ⟨245, true, (312491/1000000)⟩⟩, ⟨.polynomial 41, [80, 6, 32], ⟨124, true, (455239/1000000)⟩⟩, ⟨.polynomial 44, [82, 31, 19], ⟨248, true, (159659/500000)⟩⟩, ⟨.polynomial 5, [91, 87, 5, 54, 65], ⟨28, true, (117937/1000000)⟩⟩, ⟨.polynomial 8, [89, 8, 88, 86, 12], ⟨78, true, (181839/1000000)⟩⟩, ⟨.polynomial 37, [92, 30, 6, 26, 24], ⟨13, true, (38779/200000)⟩⟩, ⟨.polynomial 42, [27, 37, 4, 78, 60], ⟨127, true, (136413/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (136413/1000000)⟩, ⟨13, true, (38779/200000)⟩, ⟨78, true, (181839/1000000)⟩, ⟨28, true, (117937/1000000)⟩, ⟨248, true, (159659/500000)⟩, ⟨124, true, (455239/1000000)⟩, ⟨245, true, (312491/1000000)⟩, ⟨234, true, (342233/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨127, true, (136413/1000000)⟩, ⟨13, true, (38779/200000)⟩, ⟨78, true, (181839/1000000)⟩, ⟨28, true, (117937/1000000)⟩, ⟨248, true, (159659/500000)⟩, ⟨245, true, (312491/1000000)⟩, ⟨234, true, (342233/1000000)⟩, ⟨16, true, (156179/500000)⟩, ⟨24, true, (301077/1000000)⟩, ⟨236, true, (156233/1000000)⟩, ⟨256, false, (39059/62500)⟩, ⟨46, false, (222581/500000)⟩, ⟨36, true, (8041/31250)⟩, ⟨17, true, (63179/500000)⟩, ⟨478, false, (59781/125000)⟩, ⟨68, false, (35337/100000)⟩, ⟨56, false, (2194/3125)⟩, ⟨468, true, (3409/31250)⟩, ⟨36, false, (455799/1000000)⟩, ⟨46, true, (290531/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21, 24, 27, 35, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [19, 31, 49, 17, 15], ⟨467, true, (105171/1000000)⟩⟩, ⟨.polynomial 14, [4, 42, 52, 49, 24], ⟨38, true, (114411/1000000)⟩⟩, ⟨.polynomial 15, [53, 33, 4, 19, 16], ⟨68, true, (11027/62500)⟩⟩, ⟨.polynomial 16, [56, 35, 45, 16, 22, 43, 21], ⟨147, true, (113331/500000)⟩⟩, ⟨.polynomial 45, [12, 35, 8, 53, 7, 3, 33], ⟨267, true, (11637/125000)⟩⟩, ⟨.polynomial 17, [58, 36, 46, 54, 3, 4, 34], ⟨367, true, (5659/50000)⟩⟩, ⟨.polynomial 43, [61, 23, 12, 3, 14, 45, 36], ⟨268, true, (58693/500000)⟩⟩, ⟨.polynomial 19, [59, 56, 6], ⟨46, true, (291171/1000000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (291171/1000000)⟩, ⟨268, true, (58693/500000)⟩, ⟨367, true, (5659/50000)⟩, ⟨267, true, (11637/125000)⟩, ⟨147, true, (113331/500000)⟩, ⟨68, true, (11027/62500)⟩, ⟨38, true, (114411/1000000)⟩, ⟨467, true, (105171/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [54, 8, 4], ⟨124, true, (18243/40000)⟩⟩, ⟨.polynomial 23, [51, 3, 8], ⟨347, true, (311351/1000000)⟩⟩, ⟨.polynomial 24, [50, 4, 42], ⟨136, true, (14959/50000)⟩⟩, ⟨.polynomial 25, [10, 28, 42], ⟨478, true, (307259/1000000)⟩⟩, ⟨.polynomial 27, [19, 23], ⟨14, true, (88217/500000)⟩⟩, ⟨.polynomial 40, [20, 29], ⟨15, true, (24497/250000)⟩⟩, ⟨.polynomial 28, [20], ⟨123, true, (342233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [45, 57, 7, 27, 45], ⟨36, false, (455159/1000000)⟩⟩]
def state29 : List Endpoint := [⟨36, false, (455159/1000000)⟩, ⟨123, true, (342233/1000000)⟩, ⟨15, true, (24497/250000)⟩, ⟨14, true, (88217/500000)⟩, ⟨478, true, (307259/1000000)⟩, ⟨136, true, (14959/50000)⟩, ⟨347, true, (311351/1000000)⟩, ⟨124, true, (18243/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [46, 58, 8, 28, 70, 42, 40], ⟨126, false, (138793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [47, 59, 9, 29, 4, 60], ⟨146, true, (16269/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [48, 60, 10, 30, 69, 59], ⟨468, true, (109159/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [30, 18, 68, 71, 70, 16], ⟨78, true, (45461/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [31, 19, 69, 72, 75, 26, 29], ⟨237, true, (79139/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [50, 2, 18, 13, 42, 49], ⟨56, false, (350979/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [51, 3, 19, 14, 51], ⟨68, false, (352659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [52, 11, 3, 75, 52], ⟨478, false, (95629/200000)⟩⟩]
def state30 : List Endpoint := [⟨478, false, (95629/200000)⟩, ⟨68, false, (352659/1000000)⟩, ⟨56, false, (350979/500000)⟩, ⟨237, true, (79139/500000)⟩, ⟨78, true, (45461/250000)⟩, ⟨468, true, (109159/1000000)⟩, ⟨146, true, (16269/62500)⟩, ⟨126, false, (138793/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [34, 57, 19, 68, 78, 10, 31], ⟨17, true, (63193/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 57, 20, 25, 30, 63, 62], ⟨457, true, (63253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [48, 8, 15, 68, 79, 27], ⟨36, true, (257461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [49, 9, 16, 69, 57, 14], ⟨46, false, (445059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [50, 10, 17, 70, 55, 53, 73], ⟨256, false, (624937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 25, 69, 19, 14, 20], ⟨127, true, (136893/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [6, 61, 11, 29, 81, 10], ⟨68, true, (88249/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [7, 62, 12, 30, 37, 10, 79], ⟨236, true, (78189/500000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (78189/500000)⟩, ⟨68, true, (88249/500000)⟩, ⟨127, true, (136893/1000000)⟩, ⟨256, false, (624937/1000000)⟩, ⟨46, false, (445059/1000000)⟩, ⟨36, true, (257461/1000000)⟩, ⟨457, true, (63253/500000)⟩, ⟨17, true, (63193/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [7, 81, 64], ⟨16, true, (156193/500000)⟩⟩, ⟨.polynomial 32, [1, 80, 75], ⟨234, true, (171189/500000)⟩⟩, ⟨.polynomial 33, [80, 78, 8], ⟨245, true, (156253/500000)⟩⟩, ⟨.polynomial 41, [81, 5, 31], ⟨124, true, (91311/200000)⟩⟩, ⟨.polynomial 44, [83, 29, 17], ⟨248, true, (63909/200000)⟩⟩, ⟨.polynomial 8, [89, 6, 88, 86, 9], ⟨78, true, (1819/10000)⟩⟩, ⟨.polynomial 37, [92, 27, 5, 23, 21], ⟨13, true, (48537/250000)⟩⟩, ⟨.polynomial 42, [24, 35, 3, 79, 61], ⟨127, true, (8559/62500)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (8559/62500)⟩, ⟨13, true, (48537/250000)⟩, ⟨78, true, (1819/10000)⟩, ⟨248, true, (63909/200000)⟩, ⟨124, true, (91311/200000)⟩, ⟨245, true, (156253/500000)⟩, ⟨234, true, (171189/500000)⟩, ⟨16, true, (156193/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (8559/62500)⟩, ⟨13, true, (48537/250000)⟩, ⟨78, true, (1819/10000)⟩, ⟨248, true, (63909/200000)⟩, ⟨245, true, (156253/500000)⟩, ⟨234, true, (171189/500000)⟩, ⟨16, true, (156193/500000)⟩, ⟨236, true, (78189/500000)⟩, ⟨256, false, (624937/1000000)⟩, ⟨46, false, (445059/1000000)⟩, ⟨36, true, (257461/1000000)⟩, ⟨17, true, (63193/500000)⟩, ⟨478, false, (95629/200000)⟩, ⟨68, false, (352659/1000000)⟩, ⟨56, false, (350979/500000)⟩, ⟨468, true, (109159/1000000)⟩, ⟨36, false, (455159/1000000)⟩, ⟨46, true, (291171/1000000)⟩, ⟨38, true, (114411/1000000)⟩, ⟨28, true, (117937/1000000)⟩, ⟨24, true, (301077/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 21, 24, 32, 38, 43, 48, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 12, [17, 31, 49, 15, 13], ⟨467, true, (105571/1000000)⟩⟩, ⟨.polynomial 15, [52, 32, 3, 16, 13], ⟨68, true, (176511/1000000)⟩⟩, ⟨.polynomial 16, [55, 34, 44, 13, 19, 42, 18], ⟨147, true, (227117/1000000)⟩⟩, ⟨.polynomial 45, [23, 34, 6, 52, 22, 2, 32], ⟨267, true, (46593/500000)⟩⟩, ⟨.polynomial 17, [57, 35, 45, 53, 22, 3, 33], ⟨367, true, (113241/1000000)⟩⟩, ⟨.polynomial 43, [60, 20, 10, 3, 25, 44, 35], ⟨268, true, (117457/1000000)⟩⟩, ⟨.polynomial 19, [58, 55, 5], ⟨46, true, (291571/1000000)⟩⟩, ⟨.polynomial 39, [53, 7, 4], ⟨124, true, (457061/1000000)⟩⟩]
def state33 : List Endpoint := [⟨124, true, (457061/1000000)⟩, ⟨46, true, (291571/1000000)⟩, ⟨268, true, (117457/1000000)⟩, ⟨367, true, (113241/1000000)⟩, ⟨267, true, (46593/500000)⟩, ⟨147, true, (227117/1000000)⟩, ⟨68, true, (176511/1000000)⟩, ⟨467, true, (105571/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [50, 3, 7], ⟨347, true, (77953/250000)⟩⟩, ⟨.polynomial 24, [49, 4, 41], ⟨136, true, (299241/1000000)⟩⟩, ⟨.polynomial 25, [9, 25, 41], ⟨478, true, (30773/100000)⟩⟩, ⟨.polynomial 27, [17, 20], ⟨14, true, (176481/1000000)⟩⟩, ⟨.polynomial 40, [18, 26], ⟨15, true, (49017/500000)⟩⟩, ⟨.polynomial 28, [18], ⟨123, true, (171189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [44, 56, 7, 24, 44], ⟨36, false, (454759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [45, 57, 8, 25, 69, 41, 39], ⟨126, false, (693861/1000000)⟩⟩]
def state34 : List Endpoint := [⟨126, false, (693861/1000000)⟩, ⟨36, false, (454759/1000000)⟩, ⟨123, true, (171189/500000)⟩, ⟨15, true, (49017/500000)⟩, ⟨14, true, (176481/1000000)⟩, ⟨478, true, (30773/100000)⟩, ⟨136, true, (299241/1000000)⟩, ⟨347, true, (77953/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [46, 58, 9, 26, 4, 59], ⟨146, true, (1629/6250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [47, 59, 10, 27, 68, 58], ⟨468, true, (109203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [27, 17, 67, 70, 69, 16], ⟨78, true, (90951/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [28, 18, 68, 71, 74, 24, 26], ⟨237, true, (158353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [49, 2, 18, 13, 42, 48], ⟨56, false, (140377/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [50, 3, 19, 14, 50], ⟨68, false, (70443/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [51, 11, 3, 74, 51], ⟨478, false, (478087/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [31, 56, 19, 67, 77, 10, 29], ⟨17, true, (63199/500000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (63199/500000)⟩, ⟨478, false, (478087/1000000)⟩, ⟨68, false, (70443/200000)⟩, ⟨56, false, (140377/200000)⟩, ⟨237, true, (158353/1000000)⟩, ⟨78, true, (90951/500000)⟩, ⟨468, true, (109203/1000000)⟩, ⟨146, true, (1629/6250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 56, 20, 24, 28, 62, 61], ⟨457, true, (126517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [48, 8, 15, 67, 78, 26], ⟨36, true, (4024/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [49, 9, 16, 68, 56, 14], ⟨46, false, (88999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [50, 10, 17, 69, 54, 52, 72], ⟨256, false, (624933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 25, 68, 19, 14, 20], ⟨127, true, (137213/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [6, 60, 11, 28, 80, 10], ⟨68, true, (176549/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [7, 61, 12, 29, 35, 10, 78], ⟨236, true, (78219/500000)⟩⟩, ⟨.polynomial 31, [7, 80, 63], ⟨16, true, (156199/500000)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (156199/500000)⟩, ⟨236, true, (78219/500000)⟩, ⟨68, true, (176549/1000000)⟩, ⟨127, true, (137213/1000000)⟩, ⟨256, false, (624933/1000000)⟩, ⟨46, false, (88999/200000)⟩, ⟨36, true, (4024/15625)⟩, ⟨457, true, (126517/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [1, 79, 74], ⟨234, true, (171219/500000)⟩⟩, ⟨.polynomial 33, [79, 77, 8], ⟨245, true, (312517/1000000)⟩⟩, ⟨.polynomial 41, [80, 5, 31], ⟨124, true, (45733/100000)⟩⟩, ⟨.polynomial 44, [82, 29, 17], ⟨248, true, (15983/50000)⟩⟩, ⟨.polynomial 8, [88, 6, 87, 85, 9], ⟨78, true, (181937/1000000)⟩⟩, ⟨.polynomial 37, [91, 27, 5, 23, 21], ⟨13, true, (194257/1000000)⟩⟩, ⟨.polynomial 42, [24, 35, 3, 78, 61], ⟨127, true, (137241/1000000)⟩⟩, ⟨.polynomial 12, [32, 70, 88, 21, 17], ⟨467, true, (105821/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (105821/1000000)⟩, ⟨127, true, (137241/1000000)⟩, ⟨13, true, (194257/1000000)⟩, ⟨78, true, (181937/1000000)⟩, ⟨248, true, (15983/50000)⟩, ⟨124, true, (45733/100000)⟩, ⟨245, true, (312517/1000000)⟩, ⟨234, true, (171219/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨467, true, (105821/1000000)⟩, ⟨127, true, (137241/1000000)⟩, ⟨13, true, (194257/1000000)⟩, ⟨78, true, (181937/1000000)⟩, ⟨248, true, (15983/50000)⟩, ⟨245, true, (312517/1000000)⟩, ⟨234, true, (171219/500000)⟩, ⟨16, true, (156199/500000)⟩, ⟨236, true, (78219/500000)⟩, ⟨256, false, (624933/1000000)⟩, ⟨46, false, (88999/200000)⟩, ⟨36, true, (4024/15625)⟩, ⟨17, true, (63199/500000)⟩, ⟨478, false, (478087/1000000)⟩, ⟨56, false, (140377/200000)⟩, ⟨468, true, (109203/1000000)⟩, ⟨36, false, (454759/1000000)⟩, ⟨46, true, (291571/1000000)⟩, ⟨38, true, (114411/1000000)⟩, ⟨28, true, (117937/1000000)⟩, ⟨24, true, (301077/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 19, 22, 25, 33, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 15, [51, 31, 3, 15, 13], ⟨68, true, (176557/1000000)⟩⟩, ⟨.polynomial 16, [54, 33, 43, 13, 18, 41, 17], ⟨147, true, (113701/500000)⟩⟩, ⟨.polynomial 45, [22, 33, 6, 51, 21, 2, 31], ⟨267, true, (2331/25000)⟩⟩, ⟨.polynomial 17, [56, 34, 44, 52, 21, 3, 32], ⟨367, true, (113279/1000000)⟩⟩, ⟨.polynomial 43, [59, 19, 10, 3, 24, 43, 34], ⟨268, true, (117493/1000000)⟩⟩, ⟨.polynomial 19, [57, 54, 5], ⟨46, true, (291821/1000000)⟩⟩, ⟨.polynomial 39, [52, 7, 4], ⟨124, true, (457643/1000000)⟩⟩, ⟨.polynomial 23, [49, 3, 7], ⟨347, true, (3121/10000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (3121/10000)⟩, ⟨124, true, (457643/1000000)⟩, ⟨46, true, (291821/1000000)⟩, ⟨268, true, (117493/1000000)⟩, ⟨367, true, (113279/1000000)⟩, ⟨267, true, (2331/25000)⟩, ⟨147, true, (113701/500000)⟩, ⟨68, true, (176557/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [48, 4, 40], ⟨136, true, (299279/1000000)⟩⟩, ⟨.polynomial 25, [9, 24, 40], ⟨478, true, (38503/125000)⟩⟩, ⟨.polynomial 27, [17, 20], ⟨14, true, (176507/1000000)⟩⟩, ⟨.polynomial 40, [18, 25], ⟨15, true, (4903/50000)⟩⟩, ⟨.polynomial 28, [18], ⟨123, true, (171219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [43, 55, 7, 24, 43], ⟨36, false, (454509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [44, 56, 8, 25, 68, 40, 38], ⟨126, false, (693797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [45, 57, 9, 26, 4, 58], ⟨146, true, (260849/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (260849/1000000)⟩, ⟨126, false, (693797/1000000)⟩, ⟨36, false, (454509/1000000)⟩, ⟨123, true, (171219/500000)⟩, ⟨15, true, (4903/50000)⟩, ⟨14, true, (176507/1000000)⟩, ⟨478, true, (38503/125000)⟩, ⟨136, true, (299279/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [46, 58, 10, 27, 67, 57], ⟨468, true, (109231/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [27, 17, 66, 69, 68, 16], ⟨78, true, (90969/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [28, 18, 67, 70, 73, 24, 26], ⟨237, true, (39597/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [48, 2, 18, 13, 41, 47], ⟨56, false, (8773/12500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [49, 3, 19, 14, 49], ⟨68, false, (351937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [50, 11, 3, 73, 50], ⟨478, false, (478051/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [31, 55, 19, 66, 76, 10, 29], ⟨17, true, (31601/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 55, 20, 24, 28, 61, 60], ⟨457, true, (31631/250000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (31631/250000)⟩, ⟨17, true, (31601/250000)⟩, ⟨478, false, (478051/1000000)⟩, ⟨68, false, (351937/1000000)⟩, ⟨56, false, (8773/12500)⟩, ⟨237, true, (39597/250000)⟩, ⟨78, true, (90969/500000)⟩, ⟨468, true, (109231/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [47, 8, 15, 66, 77, 26], ⟨36, true, (257577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [48, 9, 16, 67, 55, 14], ⟨46, false, (111239/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [49, 10, 17, 68, 53, 51, 71], ⟨256, false, (62493/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [50, 25, 67, 19, 14, 20], ⟨127, true, (137401/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [6, 59, 11, 28, 79, 10], ⟨68, true, (88291/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [7, 60, 12, 29, 35, 10, 77], ⟨236, true, (78233/500000)⟩⟩, ⟨.polynomial 31, [7, 79, 62], ⟨16, true, (78101/250000)⟩⟩, ⟨.polynomial 32, [1, 78, 73], ⟨234, true, (171233/500000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (171233/500000)⟩, ⟨16, true, (78101/250000)⟩, ⟨236, true, (78233/500000)⟩, ⟨68, true, (88291/500000)⟩, ⟨127, true, (137401/1000000)⟩, ⟨256, false, (62493/100000)⟩, ⟨46, false, (111239/250000)⟩, ⟨36, true, (257577/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 33, [78, 76, 8], ⟨245, true, (78131/250000)⟩⟩, ⟨.polynomial 41, [79, 5, 31], ⟨124, true, (457803/1000000)⟩⟩, ⟨.polynomial 44, [81, 29, 17], ⟨248, true, (79931/250000)⟩⟩, ⟨.polynomial 8, [87, 6, 86, 84, 9], ⟨78, true, (181959/1000000)⟩⟩, ⟨.polynomial 37, [90, 27, 5, 23, 21], ⟨13, true, (19431/100000)⟩⟩, ⟨.polynomial 42, [24, 35, 3, 77, 60], ⟨127, true, (68709/500000)⟩⟩, ⟨.polynomial 12, [32, 69, 87, 21, 17], ⟨467, true, (52989/500000)⟩⟩, ⟨.polynomial 15, [90, 70, 3, 22, 17], ⟨68, true, (88293/500000)⟩⟩]
def state42 : List Endpoint := [⟨68, true, (88293/500000)⟩, ⟨467, true, (52989/500000)⟩, ⟨127, true, (68709/500000)⟩, ⟨13, true, (19431/100000)⟩, ⟨78, true, (181959/1000000)⟩, ⟨248, true, (79931/250000)⟩, ⟨124, true, (457803/1000000)⟩, ⟨245, true, (78131/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨68, true, (88293/500000)⟩, ⟨467, true, (52989/500000)⟩, ⟨127, true, (68709/500000)⟩, ⟨13, true, (19431/100000)⟩, ⟨248, true, (79931/250000)⟩, ⟨245, true, (78131/250000)⟩, ⟨234, true, (171233/500000)⟩, ⟨16, true, (78101/250000)⟩, ⟨236, true, (78233/500000)⟩, ⟨256, false, (62493/100000)⟩, ⟨46, false, (111239/250000)⟩, ⟨36, true, (257577/1000000)⟩, ⟨17, true, (31601/250000)⟩, ⟨56, false, (8773/12500)⟩, ⟨468, true, (109231/1000000)⟩, ⟨36, false, (454509/1000000)⟩, ⟨46, true, (291821/1000000)⟩, ⟨38, true, (114411/1000000)⟩, ⟨28, true, (117937/1000000)⟩, ⟨24, true, (301077/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨45, false, (168471/250000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 5, 7, 8, 9, 10, 13, 14, 15, 17, 20, 23, 26, 34, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 16, [52, 31, 41, 12, 16, 39, 15], ⟨147, true, (227579/1000000)⟩⟩, ⟨.polynomial 45, [20, 31, 5, 49, 19, 2, 29], ⟨267, true, (11659/125000)⟩⟩, ⟨.polynomial 17, [54, 32, 42, 50, 19, 3, 30], ⟨367, true, (113303/1000000)⟩⟩, ⟨.polynomial 43, [57, 17, 9, 3, 22, 41, 32], ⟨268, true, (58757/500000)⟩⟩, ⟨.polynomial 19, [55, 52, 5], ⟨46, true, (145989/500000)⟩⟩, ⟨.polynomial 39, [50, 7, 4], ⟨124, true, (457997/1000000)⟩⟩, ⟨.polynomial 23, [47, 3, 7], ⟨347, true, (312281/1000000)⟩⟩, ⟨.polynomial 24, [46, 4, 38], ⟨136, true, (299303/1000000)⟩⟩]
def state43 : List Endpoint := [⟨136, true, (299303/1000000)⟩, ⟨347, true, (312281/1000000)⟩, ⟨124, true, (457997/1000000)⟩, ⟨46, true, (145989/500000)⟩, ⟨268, true, (58757/500000)⟩, ⟨367, true, (113303/1000000)⟩, ⟨267, true, (11659/125000)⟩, ⟨147, true, (227579/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 25, [9, 22, 38], ⟨478, true, (308209/1000000)⟩⟩, ⟨.polynomial 27, [16, 19], ⟨14, true, (176523/1000000)⟩⟩, ⟨.polynomial 40, [17, 23], ⟨15, true, (3923/40000)⟩⟩, ⟨.polynomial 28, [17], ⟨123, true, (171233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [41, 53, 7, 23, 41], ⟨36, false, (28397/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [42, 54, 8, 24, 66, 38, 36], ⟨126, false, (173439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [43, 55, 9, 25, 4, 56], ⟨146, true, (260981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [44, 56, 10, 26, 65, 55], ⟨468, true, (109249/1000000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (109249/1000000)⟩, ⟨146, true, (260981/1000000)⟩, ⟨126, false, (173439/250000)⟩, ⟨36, false, (28397/62500)⟩, ⟨123, true, (171233/500000)⟩, ⟨15, true, (3923/40000)⟩, ⟨14, true, (176523/1000000)⟩, ⟨478, true, (308209/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [26, 17, 64, 67, 66, 16], ⟨78, true, (4549/25000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [27, 18, 65, 68, 71, 23, 25], ⟨237, true, (31681/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [46, 2, 18, 13, 39, 45], ⟨56, false, (175453/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,8, true⟩, [47, 3, 19, 14, 47], ⟨68, false, (175881/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [48, 11, 3, 71, 48], ⟨478, false, (478029/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [30, 53, 19, 64, 74, 10, 28], ⟨17, true, (15801/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [8, 53, 20, 24, 27, 59, 58], ⟨457, true, (126529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 8, 15, 64, 75, 26], ⟨36, true, (128801/500000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (128801/500000)⟩, ⟨457, true, (126529/1000000)⟩, ⟨17, true, (15801/125000)⟩, ⟨478, false, (478029/1000000)⟩, ⟨68, false, (175881/500000)⟩, ⟨56, false, (175453/250000)⟩, ⟨237, true, (31681/200000)⟩, ⟨78, true, (4549/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [46, 9, 16, 65, 53, 14], ⟨46, false, (444931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [47, 10, 17, 66, 51, 49, 69], ⟨256, false, (624929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 25, 65, 19, 14, 20], ⟨127, true, (27503/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [6, 57, 11, 28, 77, 10], ⟨68, true, (88301/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [7, 58, 12, 29, 34, 10, 75], ⟨236, true, (156481/1000000)⟩⟩, ⟨.polynomial 31, [7, 77, 60], ⟨16, true, (39051/125000)⟩⟩, ⟨.polynomial 32, [1, 76, 71], ⟨234, true, (342481/1000000)⟩⟩, ⟨.polynomial 33, [76, 74, 8], ⟨245, true, (312529/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (312529/1000000)⟩, ⟨234, true, (342481/1000000)⟩, ⟨16, true, (39051/125000)⟩, ⟨236, true, (156481/1000000)⟩, ⟨68, true, (88301/500000)⟩, ⟨127, true, (27503/200000)⟩, ⟨256, false, (624929/1000000)⟩, ⟨46, false, (444931/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨245, true, (312529/1000000)⟩, ⟨234, true, (342481/1000000)⟩, ⟨16, true, (39051/125000)⟩, ⟨236, true, (156481/1000000)⟩, ⟨68, true, (88301/500000)⟩, ⟨127, true, (27503/200000)⟩, ⟨256, false, (624929/1000000)⟩, ⟨46, false, (444931/1000000)⟩, ⟨36, true, (128801/500000)⟩, ⟨17, true, (15801/125000)⟩, ⟨68, false, (175881/500000)⟩, ⟨56, false, (175453/250000)⟩, ⟨468, true, (109249/1000000)⟩, ⟨126, false, (173439/250000)⟩, ⟨36, false, (28397/62500)⟩, ⟨123, true, (171233/500000)⟩, ⟨136, true, (299303/1000000)⟩, ⟨46, true, (145989/500000)⟩, ⟨268, true, (58757/500000)⟩, ⟨147, true, (227579/1000000)⟩, ⟨38, true, (114411/1000000)⟩, ⟨28, true, (117937/1000000)⟩, ⟨24, true, (301077/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 16, 18, 19, 20, 24, 27, 28, 31, 49, 50, 51, 52, 54, 60, 61, 62, 63, 64, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 41, [38, 5, 19], ⟨124, true, (229047/500000)⟩⟩, ⟨.polynomial 44, [40, 19, 13], ⟨248, true, (319763/1000000)⟩⟩, ⟨.polynomial 8, [46, 6, 45, 43, 9], ⟨78, true, (90987/500000)⟩⟩, ⟨.polynomial 37, [49, 19, 5, 18, 16], ⟨13, true, (194339/1000000)⟩⟩, ⟨.polynomial 42, [19, 23, 3, 37, 28], ⟨127, true, (68763/500000)⟩⟩, ⟨.polynomial 12, [22, 32, 46, 17, 15], ⟨467, true, (106077/1000000)⟩⟩, ⟨.polynomial 16, [51, 34, 41, 15, 23, 39, 20], ⟨147, true, (227691/1000000)⟩⟩, ⟨.polynomial 45, [29, 34, 5, 48, 28, 1, 32], ⟨267, true, (93293/1000000)⟩⟩]
def state47 : List Endpoint := [⟨267, true, (93293/1000000)⟩, ⟨147, true, (227691/1000000)⟩, ⟨467, true, (106077/1000000)⟩, ⟨127, true, (68763/500000)⟩, ⟨13, true, (194339/1000000)⟩, ⟨78, true, (90987/500000)⟩, ⟨248, true, (319763/1000000)⟩, ⟨124, true, (229047/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 17, [53, 35, 42, 49, 28, 2, 33], ⟨367, true, (56659/500000)⟩⟩, ⟨.polynomial 19, [53, 50, 3], ⟨46, true, (292077/1000000)⟩⟩, ⟨.polynomial 46, [54, 35, 7], ⟨478, false, (95603/200000)⟩⟩, ⟨.polynomial 47, [6, 3, 39], ⟨126, true, (323819/1000000)⟩⟩, ⟨.polynomial 25, [6, 24, 39], ⟨478, true, (154163/500000)⟩⟩, ⟨.polynomial 25, [7, 2, 40], ⟨468, false, (139469/500000)⟩⟩, ⟨.polynomial 27, [16, 21], ⟨14, true, (176533/1000000)⟩⟩, ⟨.polynomial 40, [17, 26], ⟨15, true, (19617/200000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (19617/200000)⟩, ⟨14, true, (176533/1000000)⟩, ⟨468, false, (139469/500000)⟩, ⟨478, true, (154163/500000)⟩, ⟨126, true, (323819/1000000)⟩, ⟨478, false, (95603/200000)⟩, ⟨46, true, (292077/1000000)⟩, ⟨367, true, (56659/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 28, [17], ⟨123, true, (342481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [43, 52, 7, 25, 13, 41], ⟨136, false, (226417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [44, 53, 8, 26, 3, 54], ⟨146, true, (32633/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [45, 54, 9, 27, 62, 53], ⟨468, true, (5463/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [46, 55, 10, 28, 62, 43, 52], ⟨569, true, (23717/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 2,3, false⟩, [28, 15, 62, 65, 68, 22, 24], ⟨237, true, (31683/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,1, true⟩, [28, 51, 14, 59, 68, 6, 24], ⟨17, true, (12641/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [5, 51, 14, 56, 46, 53, 2], ⟨579, true, (56677/500000)⟩⟩]
def state49 : List Endpoint := [⟨579, true, (56677/500000)⟩, ⟨17, true, (12641/100000)⟩, ⟨237, true, (31683/200000)⟩, ⟨569, true, (23717/200000)⟩, ⟨468, true, (5463/50000)⟩, ⟨146, true, (32633/125000)⟩, ⟨136, false, (226417/500000)⟩, ⟨123, true, (342481/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨579, true, (56677/500000)⟩, ⟨17, true, (12641/100000)⟩, ⟨237, true, (31683/200000)⟩, ⟨468, true, (5463/50000)⟩, ⟨146, true, (32633/125000)⟩, ⟨123, true, (342481/1000000)⟩, ⟨468, false, (139469/500000)⟩, ⟨478, true, (154163/500000)⟩, ⟨126, true, (323819/1000000)⟩, ⟨478, false, (95603/200000)⟩, ⟨46, true, (292077/1000000)⟩, ⟨147, true, (227691/1000000)⟩, ⟨467, true, (106077/1000000)⟩, ⟨78, true, (90987/500000)⟩, ⟨245, true, (312529/1000000)⟩, ⟨234, true, (342481/1000000)⟩, ⟨16, true, (39051/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 7, 10, 11, 12, 13, 14, 17, 18, 21, 24, 25, 26, 51, 52, 54, 55, 61, 63, 64, 65, 67, 68, 69] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [9, 17, 3, 12, 25, 13], ⟨68, true, (88307/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [10, 18, 4, 13, 16, 3, 24], ⟨236, true, (156489/1000000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (156489/1000000)⟩, ⟨68, true, (88307/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-342481/1000000),[])]
def factor4 : Polynomial := [((687471/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-156489/1000000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-5463/50000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((139469/500000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-39051/125000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-31683/200000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-154163/500000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-56677/500000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-12641/100000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-106077/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-32633/125000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-227691/1000000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-88307/500000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-90987/500000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-292077/1000000),[])]
def factor24 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-323819/1000000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (342481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((342481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (312529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((312529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (156489/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((156489/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (5463/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((5463/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, false, (139469/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((139469/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (39051/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((39051/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (31683/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((31683/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (154163/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((154163/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (56677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((56677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (12641/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((12641/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (106077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((106077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (32633/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((32633/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (227691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((227691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (88307/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((88307/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (90987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((90987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (292077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((292077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (323819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((323819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(627/1250)), ((12539/100000),(91723/250000)), ((158277/250000),(87461/100000)), ((163501/200000),(865191/1000000)), ((158277/250000),(101671/125000)), ((163501/200000),(865191/1000000)), ((555439/1000000),(214807/250000)), ((300119/1000000),(531643/1000000)), ((77107/250000),(590531/1000000)), ((305479/1000000),(629987/1000000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((12539/100000),(60753/200000)), ((651949/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(101671/125000)), ((454829/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,3,true,(163501/200000)⟩, ⟨1,10,true,(803969/1000000)⟩, ⟨1,11,false,(36499/200000)⟩, ⟨2,1,false,(91723/250000)⟩, ⟨2,2,true,(158277/250000)⟩, ⟨3,5,true,(454829/1000000)⟩, ⟨4,4,false,(101671/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(627/1250)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(101671/125000)), ((487097/1000000),(865191/1000000)), ((186261/500000),(214807/250000)), ((12989/62500),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((651949/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(592621/1000000)⟩, ⟨6,5,false,(865191/1000000)⟩, ⟨6,13,true,(651949/1000000)⟩, ⟨7,7,true,(12989/62500)⟩, ⟨8,6,false,(214807/250000)⟩, ⟨9,6,true,(186261/500000)⟩, ⟨10,0,false,(627/1250)⟩, ⟨10,5,true,(487097/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(627/1250)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(101671/125000)), ((487097/1000000),(865191/1000000)), ((421213/1000000),(214807/250000)), ((104091/500000),(741699/1000000)), ((42609/250000),(590531/1000000)), ((248467/1000000),(417843/500000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((651949/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,true,(421213/1000000)⟩, ⟨11,9,true,(210381/1000000)⟩, ⟨12,8,false,(590531/1000000)⟩, ⟨13,9,false,(417843/500000)⟩, ⟨14,8,true,(42609/250000)⟩, ⟨15,9,true,(248467/1000000)⟩, ⟨16,7,true,(104091/500000)⟩, ⟨17,7,false,(741699/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(627/1250)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(101671/125000)), ((487097/1000000),(865191/1000000)), ((421213/1000000),(214807/250000)), ((300119/1000000),(531643/1000000)), ((77107/250000),(590531/1000000)), ((305479/1000000),(629987/1000000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((651949/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,false,(732459/1000000)⟩, ⟨19,7,false,(613839/1000000)⟩, ⟨20,9,false,(25767/40000)⟩, ⟨21,7,true,(300119/1000000)⟩, ⟨22,9,true,(305479/1000000)⟩, ⟨23,7,false,(531643/1000000)⟩, ⟨24,9,false,(629987/1000000)⟩, ⟨25,8,true,(77107/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(627/1250)), ((31/251),(91723/250000)), ((158277/250000),(87461/100000)), ((163501/200000),(865191/1000000)), ((158277/250000),(101671/125000)), ((163501/200000),(865191/1000000)), ((529729/1000000),(214807/250000)), ((300119/1000000),(531643/1000000)), ((77107/250000),(590531/1000000)), ((305479/1000000),(629987/1000000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((12539/100000),(60753/200000)), ((651949/1000000),1)]
def cutGroup4 : List Cut := [⟨26,6,true,(6592/15625)⟩, ⟨27,6,true,(529729/1000000)⟩, ⟨28,3,false,(865191/1000000)⟩, ⟨28,5,true,(163501/200000)⟩, ⟨29,2,false,(87461/100000)⟩, ⟨30,4,true,(158277/250000)⟩, ⟨30,12,false,(60753/200000)⟩, ⟨31,12,true,(12539/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨32,1,true,(12539/100000)⟩, ⟨33,6,true,(555439/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hAFP hAFQ hAEP hAEQ hBFQ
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  exact coordinate_false p hs hstate50

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmmm
